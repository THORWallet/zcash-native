use std::collections::{HashMap, HashSet, VecDeque};
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::sync::{Arc, Mutex};

use nonempty::NonEmpty;
use once_cell::sync::Lazy;
use pepper_sync::error::SyncRecoveryObservables;
use pepper_sync::wallet::SyncMode;
use zcash_address::{ToAddress, ZcashAddress};
use zcash_client_backend::data_api::error::Error as ZcbError;
use zcash_client_backend::zip321::TransactionRequest;
use zcash_keys::address::UnifiedAddress;
use zcash_keys::encoding::AddressCodec;
use zcash_keys::keys::{UnifiedFullViewingKey, UnifiedSpendingKey};
use zcash_protocol::consensus::NetworkType;
use zcash_protocol::memo::MemoBytes;
use zcash_protocol::value::Zatoshis;
use zcash_protocol::{PoolType, TxId};
use zl_common::wallet::TransactionRecord;
use pepper_sync::keys::transparent::TransparentScope;
use pepper_sync::wallet::OutputInterface;
use zl_common::status::ConfirmationStatus;
use zl_netutils::lightwallet_protocol::RawTransaction;
use zl_netutils::{GrpcIndexer, Indexer};
use zingolib::config::{ChainType, ClientConfig, WalletConfig, construct_indexer_uri};
use zingolib::data::proposal::{total_fee, ProportionalFeeProposal};
use zingolib::wallet::migration::ImmediateMigrationPlan;
use zingolib::data::receivers::{transaction_request_from_receivers, Receiver};
use zingolib::ensure_default_crypto_provider;
use zingolib::lightclient::LightClient;
use zingolib::wallet::error::ProposeSendError;
use zingolib::wallet::keys::unified::{ReceiverSelection, UnifiedKeyStore};
use zingolib::wallet::summary::data::{
    OutgoingNoteSummary, SendType, TransactionKind, TransactionSummary,
};
use zingolib::wallet::{
    PerformanceLevel, SyncConfig, TransparentAddressDiscovery, WalletSettings,
};
use zip32::AccountId;

pub type WalletResult<T> = Result<T, String>;

pub struct ClientSlot {
    pub client: LightClient,
    pub mnemonic: String,
    /// Quotes handed out by the propose calls, newest last, each under its
    /// own token. A quote stores nothing in the wallet and does not pause
    /// sync; signing re-proposes and checks the result against it.
    pub quotes: VecDeque<(String, Quote)>,
    /// Transactions signed by `create_transfer` and not yet broadcast, one
    /// entry per signing, in the order they must reach the network. A ZIP-320
    /// payment to a TEX address signs two: a shielded spend to an ephemeral
    /// transparent address, then the payment from it. `create_transfer`
    /// reports the last txid, and `broadcast_transfer` sends the whole entry.
    pub signed: VecDeque<NonEmpty<TxId>>,
}

/// What a propose call showed the user, kept so signing can refuse a
/// transaction that no longer matches it.
pub enum Quote {
    Send {
        request: TransactionRequest,
        proposal: ProportionalFeeProposal,
        /// Whether the proposal makes Sapling proofs, which need the Sapling
        /// parameters on disk before it is signed.
        proves_sapling: bool,
    },
    Ironwood {
        plan: ImmediateMigrationPlan,
    },
}

/// Enough for every quote a send screen can have open at once; older quotes
/// fall off and fail as unknown tokens.
const MAX_QUOTES: usize = 32;
static QUOTE_COUNTER: AtomicU64 = AtomicU64::new(0);

static DOCUMENT_DIR: Lazy<Mutex<Option<PathBuf>>> = Lazy::new(|| Mutex::new(None));
/// Each wallet has its own lock, so one wallet's network calls and proving
/// do not hold up the others. The map lock is held only to look a slot up.
static CLIENTS: Lazy<tokio::sync::Mutex<HashMap<String, Arc<tokio::sync::Mutex<ClientSlot>>>>> =
    Lazy::new(|| tokio::sync::Mutex::new(HashMap::new()));

const IRONWOOD_MAINNET: u32 = 3_428_143;
const IRONWOOD_TESTNET: u32 = 4_134_000;

pub struct Addresses {
    pub unified_address: String,
    pub sapling_address: String,
    pub transparent_address: String,
}

pub struct Balance {
    pub transparent_available_zatoshi: String,
    pub transparent_total_zatoshi: String,
    pub sapling_available_zatoshi: String,
    pub sapling_total_zatoshi: String,
    pub orchard_available_zatoshi: String,
    pub orchard_total_zatoshi: String,
    pub ironwood_available_zatoshi: String,
    pub ironwood_total_zatoshi: String,
}

pub struct Transaction {
    pub raw_transaction_id: String,
    pub block_time_in_seconds: i64,
    pub mined_height: i64,
    pub value: String,
    pub fee: Option<String>,
    pub to_address: Option<String>,
    pub is_shielding: bool,
    pub is_expired: bool,
    pub memos: Vec<String>,
    pub is_sent: bool,
    pub received_note_count: u32,
    pub sent_note_count: u32,
}

pub struct Poll {
    pub alias: String,
    pub status: String,
    pub scan_progress: f64,
    pub network_block_height: u32,
    pub balances: Balance,
    pub transactions: Vec<Transaction>,
}

async fn client_slot(alias: &str) -> WalletResult<Arc<tokio::sync::Mutex<ClientSlot>>> {
    CLIENTS
        .lock()
        .await
        .get(alias)
        .cloned()
        .ok_or_else(|| format!("wallet {alias} does not exist"))
}

/// Stops a slot taken out of the map, once any call still using it returns.
async fn shut_down(slot: Arc<tokio::sync::Mutex<ClientSlot>>) {
    let mut slot = slot.lock().await;
    let _ = slot.client.stop_sync();
    slot.client.go_offline().await;
    let _ = slot.client.shutdown_save_task().await;
}

fn chain_from_network(network: &str) -> WalletResult<ChainType> {
    ChainType::try_from(network).map_err(|e| e.to_string())
}

fn indexer_uri(host: &str, port: u32) -> WalletResult<http::Uri> {
    let raw = if host.contains("://") {
        host.to_string()
    } else {
        format!("https://{host}:{port}")
    };
    construct_indexer_uri(raw).map_err(|e| e.to_string())
}

fn wallet_settings() -> WalletSettings {
    WalletSettings {
        sync_config: SyncConfig {
            transparent_address_discovery: TransparentAddressDiscovery::default(),
            performance_level: PerformanceLevel::High,
            // The wallet keeps following the chain after it catches up.
            shutdown_on_completion: false,
        },
        min_confirmations: NonZeroU32::new(3).expect("3 is non-zero"),
    }
}

fn document_dir() -> WalletResult<PathBuf> {
    DOCUMENT_DIR
        .lock()
        .expect("document dir lock")
        .clone()
        .ok_or_else(|| "documentDirectory is not set".to_string())
}

fn zat_str(value: Option<zcash_protocol::value::Zatoshis>) -> String {
    value
        .map(|z| z.into_u64().to_string())
        .unwrap_or_else(|| "0".to_string())
}

fn network_type(chain: ChainType) -> NetworkType {
    match chain {
        ChainType::Mainnet => NetworkType::Main,
        ChainType::Testnet => NetworkType::Test,
        ChainType::Regtest(_) => NetworkType::Regtest,
    }
}

fn encode_sapling_from_ua(chain: ChainType, encoded_ua: &str) -> WalletResult<String> {
    let ua = UnifiedAddress::decode(&chain, encoded_ua).map_err(|e| e.to_string())?;
    let sapling = ua
        .sapling()
        .ok_or_else(|| "unified address has no sapling receiver".to_string())?;
    Ok(ZcashAddress::from_sapling(network_type(chain), sapling.to_bytes()).encode())
}

fn json_string_field(value: &json::JsonValue, field: &str) -> String {
    value[field].as_str().unwrap_or("").to_string()
}

fn json_bool_field(value: &json::JsonValue, field: &str) -> bool {
    value[field].as_bool().unwrap_or(false)
}

pub fn set_document_directory(path: String) -> WalletResult<()> {
    std::fs::create_dir_all(&path).map_err(|e| e.to_string())?;
    let path = PathBuf::from(path);
    // The Sapling proving parameters are cached beside the wallet data, in
    // the writable location the host picks.
    crate::sapling_params::set_directory(path.join("sapling-params"))?;
    *DOCUMENT_DIR.lock().expect("document dir lock") = Some(path);
    Ok(())
}

#[cfg(feature = "uniffi-backend")]
pub fn set_legacy_directory(path: String) -> WalletResult<()> {
    // The parameters adopted from the old SDK go into the cache this sets.
    document_dir()?;
    crate::legacy::set_directory(PathBuf::from(path));
    Ok(())
}

/// Set once the Sapling parameter download has been started, so a sync that
/// keeps reporting a Sapling balance does not queue it again.
static SAPLING_PARAMS_REQUESTED: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Starts the Sapling parameter download the first time a Sapling balance is
/// seen.
///
/// The parameters are ~50MB and are needed only to spend Sapling notes, so
/// they are fetched on the first receive rather than compiled in. Doing it
/// here means the download runs while the user is still looking at an
/// incoming transaction, long before they can ask to send it. Its outcome is
/// logged rather than surfaced: a failure here must not fail the poll, and
/// the spend path fetches again.
fn request_sapling_params_once(has_sapling: bool) {
    use std::sync::atomic::Ordering;
    if !has_sapling || SAPLING_PARAMS_REQUESTED.swap(true, Ordering::SeqCst) {
        return;
    }
    tokio::spawn(async {
        match crate::sapling_params::fetch().await {
            Ok(()) => eprintln!("[zcash] sapling params ready"),
            Err(e) => {
                // Allow a later poll to try again.
                SAPLING_PARAMS_REQUESTED.store(false, Ordering::SeqCst);
                eprintln!("[zcash] sapling params fetch failed: {e}");
            }
        }
    });
}

/// Account 0's spending key, derived from the phrase the app passes on every
/// launch and every signing.
fn spending_key(chain: &ChainType, mnemonic_seed: &str) -> WalletResult<UnifiedSpendingKey> {
    let mnemonic = bip0039::Mnemonic::<bip0039::English>::from_phrase(mnemonic_seed)
        .map_err(|e| e.to_string())?;
    UnifiedSpendingKey::from_seed(chain, &mnemonic.to_seed(""), AccountId::ZERO)
        .map_err(|e| format!("{e:?}"))
}

/// Account 0's viewing key, so the wallet file holds neither the seed phrase
/// nor a key that can spend. Signing puts the spending key in for the call
/// only, see `unlock_spending_key`.
fn ufvk_wallet_config(
    chain: &ChainType,
    mnemonic_seed: &str,
    birthday_height: u32,
) -> WalletResult<WalletConfig> {
    let ufvk = spending_key(chain, mnemonic_seed)?
        .to_unified_full_viewing_key()
        .encode(chain)
        .map_err(|e| e.to_string())?;
    Ok(WalletConfig::Ufvk {
        ufvk,
        birthday: birthday_height,
        wallet_settings: wallet_settings(),
    })
}

/// Puts account 0's spending key in the key store for one signing. The save
/// task is stopped first, so the wallet file is never written while the key
/// store holds the spending key. Returns the viewing key that
/// `lock_spending_key` puts back.
async fn unlock_spending_key(slot: &mut ClientSlot) -> WalletResult<UnifiedFullViewingKey> {
    let chain = slot.client.chain_type();
    let usk = spending_key(&chain, &slot.mnemonic)?;
    let ufvk = usk.to_unified_full_viewing_key();
    {
        let wallet = slot.client.wallet().read().await;
        let stored = wallet
            .unified_key_store
            .get(&AccountId::ZERO)
            .ok_or_else(|| "wallet has no account 0 keys".to_string())?;
        let stored = UnifiedFullViewingKey::try_from(stored).map_err(|e| e.to_string())?;
        let stored_orchard = stored.orchard().map(|fvk| fvk.to_bytes());
        if stored_orchard.is_none() || stored_orchard != ufvk.orchard().map(|fvk| fvk.to_bytes()) {
            return Err("spending key does not match this wallet".to_string());
        }
    }
    // The save task's last pass runs here, while the key store still holds
    // only the viewing key.
    if let Err(e) = slot.client.shutdown_save_task().await {
        slot.client.save_task().await;
        return Err(e.to_string());
    }
    slot.client
        .wallet()
        .write()
        .await
        .unified_key_store
        .insert(AccountId::ZERO, UnifiedKeyStore::Spend(Box::new(usk)));
    Ok(ufvk)
}

/// Puts the viewing key back in place of the spending key, then restarts the
/// save task, which from here on writes only the viewing key.
async fn lock_spending_key(slot: &mut ClientSlot, ufvk: UnifiedFullViewingKey) {
    slot.client
        .wallet()
        .write()
        .await
        .unified_key_store
        .insert(AccountId::ZERO, UnifiedKeyStore::View(Box::new(ufvk)));
    slot.client.save_task().await;
}

/// A file written by v0.1.1-tw.2 holds account 0's spending key. It is
/// swapped for the viewing key of the same key in place, with no rescan, and
/// the wallet is marked for saving.
async fn drop_stored_spending_key(client: &LightClient) -> WalletResult<()> {
    let mut wallet = client.wallet().write().await;
    let stored_spending_key = match wallet.unified_key_store.get(&AccountId::ZERO) {
        Some(stored @ UnifiedKeyStore::Spend(_)) => {
            Some(UnifiedFullViewingKey::try_from(stored).map_err(|e| e.to_string())?)
        }
        _ => None,
    };
    if let Some(ufvk) = stored_spending_key {
        wallet
            .unified_key_store
            .insert(AccountId::ZERO, UnifiedKeyStore::View(Box::new(ufvk)));
        wallet.mark_dirty();
    }
    Ok(())
}

/// Whether the wallet holds a transaction it built or broadcast that is not
/// mined yet.
async fn has_unmined_sends(client: &LightClient) -> bool {
    let wallet = client.wallet().read().await;
    wallet.wallet_transactions.values().any(|transaction| {
        matches!(
            transaction.status(),
            ConfirmationStatus::Calculated(_) | ConfirmationStatus::Transmitted(_)
        )
    })
}

async fn open_client(
    wallet_dir: &std::path::Path,
    chain: ChainType,
    uri: http::Uri,
    wallet_config: WalletConfig,
    overwrite: bool,
) -> WalletResult<LightClient> {
    let config = ClientConfig::builder()
        .set_wallet_dir(wallet_dir.to_path_buf())
        .set_wallet_name("zingo-wallet.dat".to_string())
        .set_chain_type(chain)
        .set_indexer_uri(uri)
        .set_wallet_config(wallet_config)
        .build()
        .map_err(|e| e.to_string())?;
    LightClient::new(config, overwrite)
        .await
        .map_err(|e| e.to_string())
}

pub async fn initialize(
    mnemonic_seed: String,
    birthday_height: u32,
    alias: String,
    network_name: String,
    default_host: String,
    default_port: u32,
    new_wallet: bool,
) -> WalletResult<()> {
    ensure_default_crypto_provider();
    let chain = chain_from_network(&network_name)?;
    let uri = indexer_uri(&default_host, default_port)?;
    let wallet_dir = document_dir()?.join(&alias);
    std::fs::create_dir_all(&wallet_dir).map_err(|e| e.to_string())?;
    let wallet_path = wallet_dir.join("zingo-wallet.dat");
    let exists = wallet_path.exists();
    if !exists {
        // The first open since the move off the ECC SDK, or a new wallet.
        let alias = alias.clone();
        let _ = tokio::task::spawn_blocking(move || crate::legacy::retire_alias(&alias)).await;
    }

    // A client still open on this wallet would keep saving to the file the
    // new one reads, so it is shut down first.
    let previous = CLIENTS.lock().await.remove(&alias);
    if let Some(previous) = previous {
        shut_down(previous).await;
    }

    // zingolib writes the wallet's keys unencrypted, so the file is built from
    // the Zcash viewing key; older phrase files are rebuilt (rescan).
    // A rebuild forgets sends that are not mined yet, so their notes would
    // look spendable until the rescan finds them: such a file is kept for
    // this launch and rebuilt on a later one, once nothing is in flight.
    let mut client = if exists && !new_wallet {
        let stored = open_client(&wallet_dir, chain, uri.clone(), WalletConfig::Read, false).await?;
        if stored.recovery_info().await.is_none() || has_unmined_sends(&stored).await {
            stored
        } else {
            drop(stored);
            std::fs::remove_file(&wallet_path).map_err(|e| e.to_string())?;
            let _ = std::fs::remove_file(wallet_dir.join("zingo-wallet.dat.tmp"));
            open_client(
                &wallet_dir,
                chain,
                uri.clone(),
                ufvk_wallet_config(&chain, &mnemonic_seed, birthday_height)?,
                true,
            )
            .await?
        }
    } else {
        open_client(
            &wallet_dir,
            chain,
            uri.clone(),
            ufvk_wallet_config(&chain, &mnemonic_seed, birthday_height)?,
            new_wallet,
        )
        .await?
    };
    // The save task writes the swapped key over the file within a second.
    drop_stored_spending_key(&client).await?;
    client.save_task().await;
    client.sync().await.map_err(|e| e.to_string())?;

    CLIENTS.lock().await.insert(
        alias,
        Arc::new(tokio::sync::Mutex::new(ClientSlot {
            client,
            mnemonic: mnemonic_seed,
            quotes: VecDeque::new(),
            signed: VecDeque::new(),
        })),
    );
    Ok(())
}

pub async fn stop(alias: String) -> WalletResult<String> {
    let slot = CLIENTS.lock().await.remove(&alias);
    if let Some(slot) = slot {
        shut_down(slot).await;
    }
    Ok("OK".to_string())
}

pub async fn rescan(alias: String) -> WalletResult<()> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    slot.client.rescan().await.map_err(|e| e.to_string())
}

pub async fn derive_unified_address(alias: String) -> WalletResult<Addresses> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    let chain = slot.client.chain_type();

    let unified_json = slot.client.unified_addresses_json().await;
    let transparent_json = slot.client.transparent_addresses_json().await;

    let mut unified_address = String::new();
    let mut sapling_source = String::new();
    if let json::JsonValue::Array(addrs) = unified_json {
        for addr in addrs {
            let encoded = json_string_field(&addr, "encoded_address");
            if json_bool_field(&addr, "has_orchard") && unified_address.is_empty() {
                unified_address = encoded.clone();
            }
            if json_bool_field(&addr, "has_sapling") && sapling_source.is_empty() {
                sapling_source = encoded;
            }
        }
    }

    if unified_address.is_empty() {
        let (_id, ua) = slot
            .client
            .generate_unified_address(ReceiverSelection::orchard_only(), AccountId::ZERO)
            .await
            .map_err(|e| e.to_string())?;
        unified_address = ua.encode(&chain);
    }
    if sapling_source.is_empty() {
        let (_id, ua) = slot
            .client
            .generate_unified_address(ReceiverSelection::sapling_only(), AccountId::ZERO)
            .await
            .map_err(|e| e.to_string())?;
        sapling_source = ua.encode(&chain);
    }

    let mut transparent_address = String::new();
    if let json::JsonValue::Array(addrs) = transparent_json {
        if let Some(addr) = addrs.first() {
            transparent_address = json_string_field(addr, "encoded_address");
        }
    }
    if transparent_address.is_empty() {
        let (_id, taddr) = slot
            .client
            .generate_transparent_address(AccountId::ZERO, false)
            .await
            .map_err(|e| e.to_string())?;
        transparent_address = taddr.encode(&chain);
    }

    let sapling_address = encode_sapling_from_ua(chain, &sapling_source)?;

    Ok(Addresses {
        unified_address,
        sapling_address,
        transparent_address,
    })
}

pub async fn get_latest_network_height(alias: String) -> WalletResult<u32> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    let info = slot.client.info().await.map_err(|e| e.to_string())?;
    Ok(u32::try_from(info.latest_block_height).unwrap_or(u32::MAX))
}

pub async fn get_birthday_height(host: String, port: u32) -> WalletResult<u32> {
    ensure_default_crypto_provider();
    let uri = indexer_uri(&host, port)?;
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let config = ClientConfig::builder()
        .set_wallet_dir(dir.path().to_path_buf())
        .set_wallet_name("zingo-wallet.dat".to_string())
        .set_indexer_uri(uri)
        .set_wallet_config(WalletConfig::NewSeed {
            no_of_accounts: NonZeroU32::new(1).expect("1 is non-zero"),
            chain_height: 1,
            wallet_settings: wallet_settings(),
        })
        .build()
        .map_err(|e| e.to_string())?;
    let mut client = LightClient::new(config, true)
        .await
        .map_err(|e| e.to_string())?;
    let info = client.info().await.map_err(|e| e.to_string())?;
    Ok(u32::try_from(info.latest_block_height).unwrap_or(u32::MAX))
}

pub fn is_valid_address(address: String, network: String) -> bool {
    chain_from_network(&network)
        .is_ok_and(|chain| zcash_keys::address::Address::decode(&chain, &address).is_some())
}

pub fn derive_viewing_key(mnemonic_seed: String, network: String) -> WalletResult<String> {
    let chain = chain_from_network(&network)?;
    let mnemonic = bip0039::Mnemonic::from_phrase(&mnemonic_seed).map_err(|e| e.to_string())?;
    let keys = UnifiedKeyStore::new_from_mnemonic(chain, &mnemonic, AccountId::ZERO)
        .map_err(|e| e.to_string())?;
    let ufvk = UnifiedFullViewingKey::try_from(&keys).map_err(|e| e.to_string())?;
    ufvk.encode(&chain).map_err(|e| e.to_string())
}

pub fn ironwood_activation_height(network: String) -> Option<u32> {
    match network.as_str() {
        "mainnet" => Some(IRONWOOD_MAINNET),
        "testnet" => Some(IRONWOOD_TESTNET),
        _ => None,
    }
}

pub async fn poll(alias: String) -> WalletResult<Poll> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;

    // A failed session leaves the wallet behind until another one starts,
    // and the client reports the failure only to a caller that polls for it.
    if let Some((recovery, description)) = slot.client.poll_sync_recovery() {
        if recovery != SyncRecoveryObservables::Abort {
            slot.client.sync().await.map_err(|e| e.to_string())?;
        }
        return Err(format!("sync failed: {description}"));
    }

    // A continuous sync session keeps running after it reaches the tip, so
    // the session being alive does not mean the wallet is behind. The latest
    // published status says whether every scan range is scanned.
    let caught_up = slot
        .client
        .latest_sync_status()
        .is_some_and(|sync| sync.is_complete());
    let status = match slot.client.sync_mode() {
        SyncMode::Shutdown => "STOPPED",
        _ if caught_up => "SYNCED",
        SyncMode::Running | SyncMode::Paused => "SYNCING",
        SyncMode::NotRunning => "STOPPED",
    };

    let mut scan_progress = 0.0_f64;
    if let Some(sync) = slot.client.latest_sync_status() {
        if sync.total_outputs > 0 {
            scan_progress =
                sync.total_outputs_scanned as f64 * 100.0 / sync.total_outputs as f64;
        }
        if status == "SYNCED" {
            scan_progress = 100.0;
        }
    }

    let mut network_block_height = 0_u32;
    if let Ok(info) = slot.client.info().await {
        network_block_height = u32::try_from(info.latest_block_height).unwrap_or(0);
    }

    let balance = slot
        .client
        .account_balance(AccountId::ZERO)
        .await
        .map_err(|e| e.to_string())?;
    let balances = Balance {
        transparent_available_zatoshi: zat_str(balance.confirmed_transparent_balance),
        transparent_total_zatoshi: zat_str(balance.total_transparent_balance),
        sapling_available_zatoshi: zat_str(balance.confirmed_sapling_balance),
        sapling_total_zatoshi: zat_str(balance.total_sapling_balance),
        orchard_available_zatoshi: zat_str(balance.confirmed_orchard_balance),
        orchard_total_zatoshi: zat_str(balance.total_orchard_balance),
        ironwood_available_zatoshi: zat_str(balance.confirmed_ironwood_balance),
        ironwood_total_zatoshi: zat_str(balance.total_ironwood_balance),
    };

    request_sapling_params_once(
        balance
            .total_sapling_balance
            .is_some_and(|value| !value.is_zero()),
    );

    // Stored data that cannot be summarized fails the same way on every poll,
    // so it must not hold back the balances and status above.
    let mut transactions = Vec::new();
    // A TEX payment is a shielded spend into an ephemeral address, then a
    // transparent spend to the recipient: show it once, as a shielded send.
    let (ephemeral_funding, ephemeral_payments) = {
        let wallet = slot.client.wallet().read().await;
        let mut funding: HashSet<TxId> = HashSet::new();
        let mut payments: HashSet<TxId> = HashSet::new();
        for coin in wallet
            .wallet_transactions
            .values()
            .flat_map(|transaction| transaction.transparent_outputs())
            .filter(|coin| matches!(coin.key_id().scope(), TransparentScope::Refund))
        {
            if let Some(spender) = coin.spending_transaction() {
                funding.insert(coin.output_id().txid());
                payments.insert(spender);
            }
        }
        (funding, payments)
    };
    if let Ok(summaries) = slot.client.transaction_summaries(false).await {
        for tx in summaries.iter() {
            if ephemeral_funding.contains(&tx.txid) {
                continue;
            }
            let is_shielding = matches!(tx.kind, TransactionKind::Sent(SendType::Shield));
            let to_address = match tx.kind {
                TransactionKind::Sent(_) => sent_to_address(tx),
                TransactionKind::Received => None,
            };
            let mined_height = if let ConfirmationStatus::Confirmed(height) = tx.status {
                u32::from(height) as i64
            } else {
                0
            };
            let is_expired = matches!(tx.status, ConfirmationStatus::Failed(_));
            let shielded_received =
                tx.sapling_notes.len() + tx.orchard_notes.len() + tx.ironwood_notes.len();
            // Zero on both counts means a transparent-only transaction.
            let shielded_sent = tx.outgoing_sapling_notes.len()
                + tx.outgoing_orchard_notes.len()
                + tx.outgoing_ironwood_notes.len()
                + tx
                    .pools_sent_from
                    .iter()
                    .filter(|pool| !matches!(pool, PoolType::Transparent))
                    .count()
                + usize::from(ephemeral_payments.contains(&tx.txid));
            transactions.push(Transaction {
                raw_transaction_id: tx.txid.to_string(),
                block_time_in_seconds: i64::from(tx.datetime),
                mined_height,
                value: tx.value.to_string(),
                fee: tx.fee.map(|fee| fee.to_string()),
                to_address,
                is_shielding,
                is_expired,
                memos: memos(tx),
                is_sent: matches!(tx.kind, TransactionKind::Sent(_)),
                received_note_count: u32::try_from(shielded_received).unwrap_or(u32::MAX),
                sent_note_count: u32::try_from(shielded_sent).unwrap_or(u32::MAX),
            });
        }
    }

    Ok(Poll {
        alias,
        status: status.to_string(),
        scan_progress,
        network_block_height,
        balances,
        transactions,
    })
}

/// The address a sent transaction paid. The outgoing notes and coins
/// include the wallet's own change, so an output the wallet also received is
/// skipped. A send to self has no other output and reports its own address.
fn sent_to_address(tx: &TransactionSummary) -> Option<String> {
    let shielded = [
        (&tx.outgoing_ironwood_notes, &tx.ironwood_notes),
        (&tx.outgoing_orchard_notes, &tx.orchard_notes),
        (&tx.outgoing_sapling_notes, &tx.sapling_notes),
    ];
    let address = |note: &OutgoingNoteSummary| {
        note.recipient_unified_address
            .clone()
            .unwrap_or_else(|| note.recipient.clone())
    };
    let external_note = shielded.iter().find_map(|(outgoing, owned)| {
        outgoing
            .iter()
            .find(|note| !owned.iter().any(|own| own.output_index == note.output_index))
            .map(address)
    });
    external_note
        .or_else(|| {
            tx.outgoing_transparent_outputs
                .iter()
                .find(|output| {
                    !tx.transparent_outputs
                        .iter()
                        .any(|own| own.output_index == output.output_index)
                })
                .map(|output| output.recipient.clone())
        })
        .or_else(|| {
            shielded
                .iter()
                .find_map(|(outgoing, _)| outgoing.first().map(address))
        })
}

/// The text memos on a transaction's outputs, each once. A note sent to self
/// appears as both an outgoing and a received note.
fn memos(tx: &TransactionSummary) -> Vec<String> {
    let received = tx
        .ironwood_notes
        .iter()
        .chain(&tx.orchard_notes)
        .chain(&tx.sapling_notes)
        .filter_map(|note| note.memo.as_ref());
    let sent = tx
        .outgoing_ironwood_notes
        .iter()
        .chain(&tx.outgoing_orchard_notes)
        .chain(&tx.outgoing_sapling_notes)
        .filter_map(|note| note.memo.as_ref());
    let mut memos: Vec<String> = Vec::new();
    for memo in sent.chain(received) {
        if !memo.is_empty() && !memos.contains(memo) {
            memos.push(memo.clone());
        }
    }
    memos
}

const STALE_QUOTE: &str = "the wallet changed since this quote; propose again";

/// Keeps a quote under a fresh token and returns the token.
fn store_quote(slot: &mut ClientSlot, quote: Quote) -> String {
    let token = format!("quote:{}", QUOTE_COUNTER.fetch_add(1, AtomicOrdering::Relaxed));
    if slot.quotes.len() >= MAX_QUOTES {
        slot.quotes.pop_front();
    }
    slot.quotes.push_back((token.clone(), quote));
    token
}

fn find_quote<'a>(slot: &'a ClientSlot, token: &str) -> WalletResult<&'a Quote> {
    slot.quotes
        .iter()
        .find(|(t, _)| t == token)
        .map(|(_, quote)| quote)
        .ok_or_else(|| "unknown proposal token".to_string())
}

fn take_quote(slot: &mut ClientSlot, token: &str) -> WalletResult<Quote> {
    let index = slot
        .quotes
        .iter()
        .position(|(t, _)| t == token)
        .ok_or_else(|| "unknown proposal token".to_string())?;
    Ok(slot.quotes.remove(index).expect("index in range").1)
}

/// True when two proposals spend the same inputs into the same outputs for
/// the same fee. Target and anchor heights are left out: they move with
/// every block, and a new block alone does not change what the user agreed
/// to.
fn same_spend(a: &ProportionalFeeProposal, b: &ProportionalFeeProposal) -> bool {
    a.proposed_version() == b.proposed_version()
        && a.steps().len() == b.steps().len()
        && a.steps().iter().zip(b.steps().iter()).all(|(x, y)| {
            x.transaction_request() == y.transaction_request()
                && x.payment_pools() == y.payment_pools()
                && x.transparent_inputs() == y.transparent_inputs()
                && x.shielded_inputs() == y.shielded_inputs()
                && x.prior_step_inputs() == y.prior_step_inputs()
                && x.balance() == y.balance()
                && x.is_shielding() == y.is_shielding()
        })
}

fn memo_bytes(memo: &str) -> WalletResult<MemoBytes> {
    MemoBytes::from_bytes(memo.as_bytes()).map_err(|_| "memo is too long".to_string())
}

fn optional_memo(memo: Option<String>) -> WalletResult<Option<MemoBytes>> {
    match memo {
        Some(value) if !value.is_empty() => Ok(Some(memo_bytes(&value)?)),
        _ => Ok(None),
    }
}

fn describe_error(err: &(dyn std::error::Error + 'static)) -> String {
    let mut parts = vec![err.to_string()];
    let mut source = err.source();
    while let Some(inner) = source {
        parts.push(inner.to_string());
        source = inner.source();
    }
    parts.join(": ")
}

fn map_propose_send_error(err: ProposeSendError) -> String {
    match &err {
        ProposeSendError::Proposal(inner) => match inner.as_ref() {
            ZcbError::InsufficientFunds {
                available,
                required,
            } => format!(
                "Error while sending funds: Insufficient balance (have {}, need {} including fee)",
                available.into_u64(),
                required.into_u64()
            ),
            _ => err.to_string(),
        },
        _ => err.to_string(),
    }
}

async fn propose_request(alias: String, request: TransactionRequest) -> WalletResult<String> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    // A preview neither stores the proposal nor pauses sync, so a quote the
    // user abandons leaves the wallet syncing.
    let proposal = slot
        .client
        .preview_send(request.clone(), AccountId::ZERO)
        .await
        .map_err(map_propose_send_error)?;
    let fee = total_fee(&proposal).map_err(|e| e.to_string())?;
    let transaction_count = proposal.steps().len();
    let proves_sapling = zingolib::wallet::sapling_params::proves_sapling(&proposal);
    let token = store_quote(
        &mut slot,
        Quote::Send {
            request,
            proposal,
            proves_sapling,
        },
    );
    Ok(json::object! {
        "proposalBase64" => token,
        "transactionCount" => transaction_count,
        "totalFee" => fee.into_u64().to_string(),
    }
    .dump())
}

pub async fn propose_transfer(
    alias: String,
    zatoshi: String,
    to_address: String,
    memo: Option<String>,
) -> WalletResult<String> {
    let amount: u64 = zatoshi
        .parse()
        .map_err(|_| format!("invalid zatoshi amount {zatoshi}"))?;
    let recipient_address =
        ZcashAddress::try_from_encoded(&to_address).map_err(|e| e.to_string())?;
    let request = transaction_request_from_receivers(vec![Receiver {
        recipient_address,
        amount: Zatoshis::from_u64(amount).map_err(|e| e.to_string())?,
        memo: optional_memo(memo)?,
    }])
    .map_err(|e| e.to_string())?;
    propose_request(alias, request).await
}

fn spend_success_json(txid: String, raw: String) -> String {
    json::object! {
        "txId" => txid,
        "raw" => raw,
    }
    .dump()
}

pub async fn create_transfer(
    alias: String,
    proposal_base64: String,
    mnemonic_seed: String,
) -> WalletResult<String> {
    let slot = client_slot(&alias).await?;
    let proves_sapling = match find_quote(&*slot.lock().await, &proposal_base64)? {
        Quote::Send { proves_sapling, .. } => *proves_sapling,
        Quote::Ironwood { .. } => false,
    };
    // Fetched outside the lock: the download can take a while, and polls
    // must keep answering meanwhile.
    if proves_sapling {
        crate::sapling_params::fetch().await?;
    }

    let mut slot = slot.lock().await;
    if slot.mnemonic != mnemonic_seed {
        return Err("mnemonic mismatch".to_string());
    }

    let quote = take_quote(&mut slot, &proposal_base64)?;
    let ufvk = unlock_spending_key(&mut slot).await?;
    let signed = sign_quote(&mut slot, quote).await;
    lock_spending_key(&mut slot, ufvk).await;
    signed
}

/// Signs a quote taken by `create_transfer`, with the spending key in the
/// key store.
async fn sign_quote(slot: &mut ClientSlot, quote: Quote) -> WalletResult<String> {
    match quote {
        Quote::Ironwood { plan } => {
            // Hold sync still across the re-plan and the migration, so the
            // notes the migration spends are the ones checked here.
            // quick_immediate_migration's own pause finds sync already
            // paused and leaves the resume to this guard.
            let _pause = slot.client.pause_sync_scoped().map_err(|e| e.to_string())?;
            let fresh = slot
                .client
                .plan_immediate_migration(AccountId::ZERO)
                .await
                .map_err(|e| e.to_string())?;
            if fresh != plan {
                return Err(STALE_QUOTE.to_string());
            }
            let summary = slot
                .client
                .quick_immediate_migration(AccountId::ZERO, true)
                .await
                .map_err(|e| describe_error(&e))?;
            let txid = summary
                .txids
                .first()
                .map(|txid| txid.to_string())
                .ok_or_else(|| "ironwood migration produced no transactions".to_string())?;
            Ok(spend_success_json(txid, String::new()))
        }
        Quote::Send {
            request, proposal, ..
        } => {
            // Storing the proposal pauses sync until it is calculated or
            // cleared, so the wallet cannot shift between this check and
            // the signing.
            let fresh = slot
                .client
                .propose_send(request, AccountId::ZERO)
                .await
                .map_err(map_propose_send_error)?;
            if !same_spend(&fresh, &proposal) {
                slot.client.clear_proposal().await;
                return Err(STALE_QUOTE.to_string());
            }
            let txids = slot
                .client
                .calculate_stored_proposal()
                .await
                .map_err(|e| describe_error(&e))?;
            // The last transaction pays the recipient; any before it fund
            // it (the ephemeral step of a TEX payment).
            let txid = *txids.last();
            if slot.signed.len() >= MAX_QUOTES {
                slot.signed.pop_front();
            }
            slot.signed.push_back(txids);
            let raw = {
                let wallet = slot.client.wallet().read().await;
                let transaction = wallet
                    .wallet_transactions
                    .get(&txid)
                    .ok_or_else(|| format!("signed tx {txid} missing from wallet"))?;
                let mut bytes = Vec::new();
                transaction
                    .transaction()
                    .write(&mut bytes)
                    .map_err(|e| e.to_string())?;
                hex::encode(bytes)
            };
            Ok(spend_success_json(txid.to_string(), raw))
        }
    }
}

pub async fn broadcast_transfer(alias: String, txid: String) -> WalletResult<String> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    let parsed = {
        let wallet = slot.client.wallet().read().await;
        wallet
            .wallet_transactions
            .keys()
            .find(|id| id.to_string() == txid)
            .copied()
            .ok_or_else(|| format!("unknown txid {txid}"))?
    };
    // Every transaction from the signing that produced this txid goes out,
    // in order, so a TEX payment's ephemeral step is followed by the payment.
    // After a restart the group is gone, so the unsent transactions this one
    // spends from stand in for it.
    let txids: Vec<TxId> = match slot.signed.iter().find(|ids| *ids.last() == parsed) {
        Some(ids) => ids.iter().copied().collect(),
        None => {
            let wallet = slot.client.wallet().read().await;
            let mut ids = unsent_parents(&wallet.wallet_transactions, parsed);
            ids.push(parsed);
            ids
        }
    };

    // Sent here rather than through zingolib's transmit, which marks a
    // transaction Failed and releases its notes when the send errors. A
    // failed send may still have reached the network, so the transaction
    // stays unsent and can be sent again until it expires.
    let uri = slot
        .client
        .indexer_uri()
        .ok_or_else(|| "no indexer configured".to_string())?;
    let mut indexer = GrpcIndexer::new(uri).await.map_err(|e| e.to_string())?;
    for id in &txids {
        let (data, height) = {
            let wallet = slot.client.wallet().read().await;
            let transaction = wallet
                .wallet_transactions
                .get(id)
                .ok_or_else(|| format!("signed tx {id} missing from wallet"))?;
            match transaction.status() {
                ConfirmationStatus::Calculated(height) => {
                    let mut data = Vec::new();
                    transaction
                        .transaction()
                        .write(&mut data)
                        .map_err(|e| e.to_string())?;
                    (data, height)
                }
                ConfirmationStatus::Failed(_) => {
                    return Err(format!("transaction {id} expired before it was sent"));
                }
                _ => continue,
            }
        };
        let raw = RawTransaction {
            data,
            height: u64::from(u32::from(height)),
        };
        match indexer.send_transaction(raw, BROADCAST_TIMEOUT).await {
            Ok(_) => {}
            Err(err) => {
                let status = zl_netutils::Status::from(err);
                if !already_known(status.message()) {
                    return Err(format!("broadcast of {id} failed: {}", status.message()));
                }
            }
        }
        let mut wallet = slot.client.wallet().write().await;
        if let Some(transaction) = wallet.wallet_transactions.get_mut(id) {
            transaction.update_status(ConfirmationStatus::Transmitted(height), now_secs(), false);
        }
        wallet.mark_dirty();
    }
    if let Some(index) = slot.signed.iter().position(|ids| *ids.last() == parsed) {
        slot.signed.remove(index);
    }
    Ok(parsed.to_string())
}

const BROADCAST_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(30);

/// A node that already has the transaction answers with an error, but the
/// transaction is out.
fn already_known(message: &str) -> bool {
    let message = message.to_ascii_lowercase();
    message.contains("txn-already") || message.contains("already in block chain")
}

/// The wallet's unsent transactions that `txid` spends transparent outputs of.
fn unsent_parents(transactions: &HashMap<TxId, TransactionRecord>, txid: TxId) -> Vec<TxId> {
    let mut parents = Vec::new();
    let Some(bundle) = transactions
        .get(&txid)
        .and_then(|transaction| transaction.transaction().transparent_bundle())
    else {
        return parents;
    };
    for input in bundle.vin() {
        let parent = TxId::from_bytes(*input.prevout().hash());
        let unsent = transactions
            .get(&parent)
            .is_some_and(|p| matches!(p.status(), ConfirmationStatus::Calculated(_)));
        if unsent && !parents.contains(&parent) {
            parents.push(parent);
        }
    }
    parents
}

fn now_secs() -> u32 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| u32::try_from(d.as_secs()).unwrap_or(u32::MAX))
        .unwrap_or(0)
}

pub async fn shield_funds(
    alias: String,
    seed: String,
    _memo: String,
    threshold: String,
) -> WalletResult<String> {
    let threshold_zats: u64 = threshold
        .parse()
        .map_err(|_| format!("invalid shield threshold {threshold}"))?;
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    if slot.mnemonic != seed {
        return Err("mnemonic mismatch".to_string());
    }

    let balance = slot
        .client
        .account_balance(AccountId::ZERO)
        .await
        .map_err(|e| e.to_string())?;
    let transparent = balance
        .confirmed_transparent_balance
        .map(|z| z.into_u64())
        .unwrap_or(0);
    if transparent < threshold_zats {
        return Err("transparent balance below shield threshold".to_string());
    }

    let ufvk = unlock_spending_key(&mut slot).await?;
    let sent: WalletResult<String> = async {
        slot.client
            .propose_shield(AccountId::ZERO)
            .await
            .map_err(|e| describe_error(&e))?;
        let txids = slot
            .client
            .send_stored_proposal(true)
            .await
            .map_err(|e| describe_error(&e))?;
        Ok(txids.first().to_string())
    }
    .await;
    lock_spending_key(&mut slot, ufvk).await;
    sent
}

pub async fn create_shield(alias: String, seed: String, threshold: String) -> WalletResult<String> {
    let threshold_zats: u64 = threshold
        .parse()
        .map_err(|_| format!("invalid shield threshold {threshold}"))?;
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    if slot.mnemonic != seed {
        return Err("mnemonic mismatch".to_string());
    }

    let balance = slot
        .client
        .account_balance(AccountId::ZERO)
        .await
        .map_err(|e| e.to_string())?;
    let transparent = balance
        .confirmed_transparent_balance
        .map(|z| z.into_u64())
        .unwrap_or(0);
    if transparent < threshold_zats {
        return Err("transparent balance below shield threshold".to_string());
    }

    let ufvk = unlock_spending_key(&mut slot).await?;
    let calculated: WalletResult<NonEmpty<TxId>> = async {
        slot.client
            .propose_shield(AccountId::ZERO)
            .await
            .map_err(|e| describe_error(&e))?;
        slot.client
            .calculate_stored_proposal()
            .await
            .map_err(|e| describe_error(&e))
    }
    .await;
    lock_spending_key(&mut slot, ufvk).await;
    let txids = calculated?;
    let txid = *txids.last();
    if slot.signed.len() >= MAX_QUOTES {
        slot.signed.pop_front();
    }
    slot.signed.push_back(txids);
    let raw = {
        let wallet = slot.client.wallet().read().await;
        let transaction = wallet
            .wallet_transactions
            .get(&txid)
            .ok_or_else(|| format!("signed tx {txid} missing from wallet"))?;
        let mut bytes = Vec::new();
        transaction
            .transaction()
            .write(&mut bytes)
            .map_err(|e| e.to_string())?;
        hex::encode(bytes)
    };
    Ok(spend_success_json(txid.to_string(), raw))
}

pub async fn propose_orchard_to_ironwood_migration(alias: String) -> WalletResult<String> {
    let slot = client_slot(&alias).await?;
    let mut slot = slot.lock().await;
    let plan = slot
        .client
        .plan_immediate_migration(AccountId::ZERO)
        .await
        .map_err(|e| e.to_string())?;
    if plan.is_empty() {
        return Err("no spendable Orchard notes to migrate".to_string());
    }
    let amount = plan.migrated.to_string();
    let fee = plan.fee.to_string();
    let token = store_quote(&mut slot, Quote::Ironwood { plan });
    Ok(json::object! {
        "amountZatoshi" => amount,
        "feeZatoshi" => fee,
        "proposalBase64" => token,
    }
    .dump())
}

pub async fn propose_fulfilling_payment_uri(
    alias: String,
    payment_uri: String,
) -> WalletResult<String> {
    let request = TransactionRequest::from_uri(&payment_uri).map_err(|e| e.to_string())?;
    propose_request(alias, request).await
}

pub async fn emit_existing_transactions(_alias: String) -> WalletResult<()> {
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zcash_protocol::consensus::BlockHeight;
    use zingolib::wallet::output::SpendStatus;
    use zingolib::wallet::summary::data::{
        BasicNoteSummary, OutgoingTransparentOutputSummary, Scope,
    };
    use zl_common::keys::KeyId;

    const UNIFIED: &str = "u1recipient";
    const SAPLING: &str = "zs1recipient";
    const TRANSPARENT: &str = "t1recipient";
    const OWN: &str = "u1own";

    fn sent() -> TransactionSummary {
        TransactionSummary {
            txid: TxId::from_bytes([0; 32]),
            datetime: 0,
            status: ConfirmationStatus::Confirmed(BlockHeight::from_u32(1)),
            blockheight: BlockHeight::from_u32(1),
            kind: TransactionKind::Sent(SendType::Send),
            value: 0,
            fee: None,
            zec_price: None,
            pools_sent_from: vec![],
            ironwood_notes: vec![],
            orchard_notes: vec![],
            sapling_notes: vec![],
            transparent_outputs: vec![],
            outgoing_ironwood_notes: vec![],
            outgoing_orchard_notes: vec![],
            outgoing_sapling_notes: vec![],
            outgoing_transparent_outputs: vec![],
            op_return_data: vec![],
        }
    }

    fn outgoing(output_index: u32, recipient: &str, unified: Option<&str>) -> OutgoingNoteSummary {
        OutgoingNoteSummary {
            value: 1,
            memo: None,
            recipient: recipient.to_string(),
            recipient_unified_address: unified.map(str::to_string),
            output_index,
            account_id: AccountId::ZERO,
            scope: Scope::External,
        }
    }

    fn owned(output_index: u32) -> BasicNoteSummary {
        BasicNoteSummary::from_parts(
            1,
            SpendStatus::Unspent,
            output_index,
            None,
            KeyId {
                account_id: AccountId::ZERO,
                scope: zip32::Scope::Internal,
            },
        )
    }

    #[test]
    fn insufficient_funds_reports_both_amounts() {
        let err = ProposeSendError::Proposal(Box::new(ZcbError::InsufficientFunds {
            available: Zatoshis::const_from_u64(10_000),
            required: Zatoshis::const_from_u64(25_000),
        }));
        assert_eq!(
            map_propose_send_error(err),
            "Error while sending funds: Insufficient balance (have 10000, need 25000 including fee)"
        );
    }

    #[test]
    fn sent_to_address_skips_change_and_prefers_the_unified_address() {
        let mut tx = sent();
        tx.outgoing_orchard_notes = vec![
            outgoing(0, OWN, Some(OWN)),
            outgoing(1, "recipient-receiver", Some(UNIFIED)),
        ];
        tx.orchard_notes = vec![owned(0)];
        assert_eq!(sent_to_address(&tx).as_deref(), Some(UNIFIED));
    }

    #[test]
    fn sent_to_address_falls_back_to_the_receiver_without_a_unified_address() {
        let mut tx = sent();
        tx.outgoing_sapling_notes = vec![outgoing(0, SAPLING, None)];
        assert_eq!(sent_to_address(&tx).as_deref(), Some(SAPLING));
    }

    #[test]
    fn sent_to_address_reports_a_transparent_recipient_after_shielded_change() {
        let mut tx = sent();
        tx.outgoing_orchard_notes = vec![outgoing(0, OWN, Some(OWN))];
        tx.orchard_notes = vec![owned(0)];
        tx.outgoing_transparent_outputs = vec![OutgoingTransparentOutputSummary {
            value: 1,
            recipient: TRANSPARENT.to_string(),
            output_index: 1,
        }];
        assert_eq!(sent_to_address(&tx).as_deref(), Some(TRANSPARENT));
    }

    #[test]
    fn sent_to_address_reports_the_own_address_for_a_send_to_self() {
        let mut tx = sent();
        tx.outgoing_orchard_notes = vec![outgoing(0, OWN, Some(OWN))];
        tx.orchard_notes = vec![owned(0)];
        assert_eq!(sent_to_address(&tx).as_deref(), Some(OWN));
    }
}

#[cfg(test)]
mod broadcast_tests {
    use super::already_known;

    #[test]
    fn a_node_that_has_the_transaction_counts_as_sent() {
        assert!(already_known("txn-already-in-mempool"));
        assert!(already_known("18: txn-already-known"));
        assert!(already_known("transaction already in block chain"));
    }

    #[test]
    fn a_rejection_does_not() {
        assert!(!already_known("bad-txns-inputs-spent"));
        assert!(!already_known("tx expired"));
        assert!(!already_known("transport error"));
    }
}

#[cfg(test)]
mod key_at_rest_tests {
    use super::*;
    use secrecy::ExposeSecret;
    use zcash_keys::keys::Era;

    const PHRASE: &str = "abandon abandon abandon abandon abandon abandon abandon abandon \
        abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon \
        abandon abandon abandon abandon abandon art";
    const OTHER_PHRASE: &str =
        "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo wrong";
    const BIRTHDAY: u32 = 3_000_000;
    const CHAIN: ChainType = ChainType::Mainnet;

    fn run<F: std::future::Future>(future: F) -> F::Output {
        tokio::runtime::Runtime::new()
            .expect("runtime")
            .block_on(future)
    }

    /// Opens the wallet the way `open_client` does, but offline: with no
    /// indexer set, the client does not dial one.
    async fn open(dir: &std::path::Path, config: WalletConfig, overwrite: bool) -> LightClient {
        ensure_default_crypto_provider();
        let config = ClientConfig::builder()
            .set_wallet_dir(dir.to_path_buf())
            .set_wallet_name("zingo-wallet.dat".to_string())
            .set_chain_type(CHAIN)
            .set_wallet_config(config)
            .build()
            .expect("config");
        LightClient::new(config, overwrite).await.expect("open wallet")
    }

    /// The config v0.1.1-tw.2 built its files from.
    fn tw2_wallet_config(phrase: &str) -> WalletConfig {
        let usk = spending_key(&CHAIN, phrase).expect("usk");
        WalletConfig::Usk {
            usk: usk.to_bytes(Era::Orchard).expose_secret().clone(),
            birthday: BIRTHDAY,
            wallet_settings: wallet_settings(),
        }
    }

    /// Whether the wallet file contains account 0's Orchard spending key.
    fn file_holds_spending_key(dir: &std::path::Path, phrase: &str) -> bool {
        let usk = spending_key(&CHAIN, phrase).expect("usk");
        let secret = usk.orchard().expect("orchard spending key").to_bytes();
        let file = std::fs::read(dir.join("zingo-wallet.dat")).expect("wallet file");
        file.windows(secret.len()).any(|window| window == secret)
    }

    async fn holds_spending_key(client: &LightClient) -> bool {
        client
            .wallet()
            .read()
            .await
            .unified_key_store
            .get(&AccountId::ZERO)
            .expect("account 0 keys")
            .is_spending_key()
    }

    async fn stored_ufvk(client: &LightClient) -> String {
        let wallet = client.wallet().read().await;
        let keys = wallet.unified_key_store.get(&AccountId::ZERO).expect("account 0 keys");
        UnifiedFullViewingKey::try_from(keys)
            .expect("ufvk")
            .encode(&CHAIN)
            .expect("encode")
    }

    fn slot(client: LightClient, phrase: &str) -> ClientSlot {
        ClientSlot {
            client,
            mnemonic: phrase.to_string(),
            quotes: VecDeque::new(),
            signed: VecDeque::new(),
        }
    }

    #[test]
    fn a_new_wallet_file_holds_only_the_viewing_key() {
        let dir = tempfile::tempdir().expect("tempdir");
        run(async {
            let config = ufvk_wallet_config(&CHAIN, PHRASE, BIRTHDAY).expect("config");
            let mut client = open(dir.path(), config, true).await;
            client.wallet().write().await.mark_dirty();
            client.flush().await.expect("flush");
            assert!(!holds_spending_key(&client).await);
            assert_eq!(
                stored_ufvk(&client).await,
                derive_viewing_key(PHRASE.to_string(), "mainnet".to_string()).expect("ufvk")
            );
        });
        assert!(!file_holds_spending_key(dir.path(), PHRASE));
    }

    #[test]
    fn a_tw2_file_has_its_spending_key_swapped_for_the_viewing_key() {
        let dir = tempfile::tempdir().expect("tempdir");
        let before = run(async {
            let mut client = open(dir.path(), tw2_wallet_config(PHRASE), true).await;
            client.wallet().write().await.mark_dirty();
            client.flush().await.expect("flush");
            stored_ufvk(&client).await
        });
        // The check below would catch the key if it were still there.
        assert!(file_holds_spending_key(dir.path(), PHRASE));

        let after = run(async {
            let mut client = open(dir.path(), WalletConfig::Read, false).await;
            assert!(holds_spending_key(&client).await);
            drop_stored_spending_key(&client).await.expect("swap");
            assert!(!holds_spending_key(&client).await);
            client.flush().await.expect("flush");
            stored_ufvk(&client).await
        });
        assert_eq!(before, after);
        assert!(!file_holds_spending_key(dir.path(), PHRASE));

        run(async {
            let client = open(dir.path(), WalletConfig::Read, false).await;
            assert!(!holds_spending_key(&client).await);
        });
    }

    #[test]
    fn the_file_is_not_written_while_the_spending_key_is_in() {
        let dir = tempfile::tempdir().expect("tempdir");
        let wallet_path = dir.path().join("zingo-wallet.dat");
        let second = std::time::Duration::from_millis(1500);
        run(async {
            let config = ufvk_wallet_config(&CHAIN, PHRASE, BIRTHDAY).expect("config");
            let mut client = open(dir.path(), config, true).await;
            client.save_task().await;
            // Let the save task write the new wallet, then take the file away
            // so any later write shows up.
            tokio::time::sleep(second).await;
            std::fs::remove_file(&wallet_path).expect("remove wallet file");
            let mut slot = slot(client, PHRASE);

            let ufvk = unlock_spending_key(&mut slot).await.expect("unlock");
            assert!(holds_spending_key(&slot.client).await);
            // A change while signing would be saved within a second if the
            // save task were running.
            slot.client.wallet().write().await.mark_dirty();
            tokio::time::sleep(second).await;
            assert!(!wallet_path.exists());

            lock_spending_key(&mut slot, ufvk).await;
            assert!(!holds_spending_key(&slot.client).await);
            tokio::time::sleep(second).await;
            assert!(wallet_path.exists());
            slot.client.shutdown_save_task().await.expect("shutdown");
        });
        assert!(!file_holds_spending_key(dir.path(), PHRASE));
    }

    #[test]
    fn another_phrase_does_not_unlock_the_wallet() {
        let dir = tempfile::tempdir().expect("tempdir");
        run(async {
            let config = ufvk_wallet_config(&CHAIN, PHRASE, BIRTHDAY).expect("config");
            let client = open(dir.path(), config, true).await;
            let mut slot = slot(client, OTHER_PHRASE);
            let err = unlock_spending_key(&mut slot).await.expect_err("mismatch");
            assert_eq!(err, "spending key does not match this wallet");
            assert!(!holds_spending_key(&slot.client).await);
        });
    }
}
