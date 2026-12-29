#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <deque>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <system_error>

#include <fcntl.h>
#include <unistd.h>

#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <interfaces/chain.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <kernel/types.h>
#include <key.h>
#include <key_io.h>
#include <logging.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/descriptor.h>
#include <script/script.h>
#include <script/sign.h>
#include <script/signingprovider.h>
#include <support/lockedpool.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>
#include <util/time.h>
#include <util/translation.h>
#include <validation.h>
#include <validationinterface.h>
#include <wallet/context.h>
#include <wallet/receive.h>
#include <wallet/scriptpubkeyman.h>
#include <wallet/sqlite.h>
#include <wallet/transaction.h>
#include <wallet/wallet.h>
#include <wallet/walletdb.h>
#include "../../../tools/fuzz_core_node_env.h"

#ifndef WC_ALLOW_ASYNC
#define WC_ALLOW_ASYNC 1
#endif

const TranslateFn G_TRANSLATION_FUN{nullptr};
const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"walletchain_fuzz_tlac"};
};

namespace {

constexpr int BASE_HEIGHT{101};
constexpr int MAX_BLKS{5};
constexpr size_t MAX_STEPS{16};

void RequireOk(bool cond, const char* msg)
{
    if (!cond) {
        std::fprintf(stderr, "walletchain fatal: %s\n", msg);
        std::abort();
    }
}

struct ActDesc {
    std::string kind;
    int arg{0};
};

struct ObsState {
    uint32_t hdr_mask{0};
    uint32_t failed_mask{0};
    int chain_tip{0};
    uint32_t mp_mask{0};
    size_t sig_q_len{0};
    int flushed_tip{0};
    int wallet_tip{0};
    int disk_tip{0};
    std::array<int, 3> tx_state{};
    std::array<int, 3> tx_blk{};
    int trusted_bal{0};
    int untrusted_bal{0};
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int hdr{-1};
    int failed{-1};
    int chainTip{-1};
    int mp{-1};
    int sigQ{-1};
    int flushedTip{-1};
    int walletTip{-1};
    int diskTip{-1};
    int wTxState{-1};
    int wTxBlk{-1};
    int act{-1};
    int obs{-1};
};

int StateCode(const char* s)
{
    if (std::strcmp(s, "NONE") == 0) return 0;
    if (std::strcmp(s, "INACTIVE") == 0) return 1;
    if (std::strcmp(s, "IN_MEMPOOL") == 0) return 2;
    if (std::strcmp(s, "CONFIRMED") == 0) return 3;
    if (std::strcmp(s, "CONFLICTED") == 0) return 4;
    std::abort();
}

class FlushSpy final : public CValidationInterface {
public:
    const std::map<uint256, int>* blk_to_id{nullptr};
    int flushed_tip{0};

    void ChainStateFlushed(const kernel::ChainstateRole&, const CBlockLocator& locator) override
    {
        if (blk_to_id && !locator.vHave.empty()) {
            auto it = blk_to_id->find(locator.vHave.front());
            if (it != blk_to_id->end()) flushed_tip = it->second;
        }
    }
};

tlac_core_env::NodeEnvOptions wc_node_opts(bool with_signals, bool auto_flush, FlushSpy* spy)
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.signals = with_signals ? tlac_core_env::SignalMode::MANUAL : tlac_core_env::SignalMode::NONE;
    opts.manual_auto_flush = auto_flush;
    opts.mempool_signals = with_signals;
    opts.register_interface = with_signals ? spy : nullptr;
    opts.script_cache_bytes = 1_MiB;
    opts.sig_cache_bytes = 1_MiB;
    opts.clear_runner_after_load = with_signals;
    opts.make_chain_interface = true;
    opts.unregister_all_on_stop = true;
    return opts;
}

struct CoreHarness {
    ECC_Context ecc_ctx;
    fs::path root;
    fs::path template_node_dir;
    fs::path template_wallet_dir;
    fs::path run_node_dir;
    fs::path run_wallet_dir;
    CKey wallet_key;
    std::array<CTransactionRef, 3> txs;
    std::array<std::shared_ptr<const CBlock>, MAX_BLKS> fork_blks;
    std::map<uint256, int> blk_to_id;
    FlushSpy flush_spy;
    tlac_core_env::CoreNodeEnv node;
    wallet::WalletContext wctx;
    std::shared_ptr<wallet::CWallet> w;
    bool initialized{false};

    void EnsureInit()
    {
        if (initialized) return;
        initialized = true;
        LogInstance().DisableLogging();
        SelectParams(ChainType::REGTEST);
        root = fs::PathFromString(tlac_common::init_pid_tmp("wc_tlac"));
        template_node_dir = root / "tpl_node";
        template_wallet_dir = root / "tpl_wallet";
        run_node_dir = root / "run_node";
        run_wallet_dir = root / "run_wallet";

        std::array<unsigned char, 32> keybytes{};
        keybytes[0] = 0x42;
        keybytes[31] = 0x19;
        wallet_key.Set(keybytes.begin(), keybytes.end(), true);
        CPubKey pubkey = wallet_key.GetPubKey();
        CScript spk_pkh = GetScriptForDestination(PKHash(pubkey));
        CScript spk_wpkh = GetScriptForDestination(WitnessV0KeyHash(pubkey));

        CKey ext_key;
        std::array<unsigned char, 32> extbytes{};
        extbytes[0] = 0x77;
        extbytes[31] = 0x23;
        ext_key.Set(extbytes.begin(), extbytes.end(), true);
        CPubKey ext_pub = ext_key.GetPubKey();
        CScript spk_ext = GetScriptForDestination(PKHash(ext_pub));

        tlac_core_env::CoreNodeEnv init_node;
        RequireOk(init_node.Start(template_node_dir, wc_node_opts(false, true, nullptr)), "init_node.Start");
        const auto& consensus = init_node.params->GetConsensus();
        std::shared_ptr<const CBlock> cur = std::make_shared<const CBlock>(init_node.params->GenesisBlock());
        SetMockTime(std::chrono::seconds{static_cast<int64_t>(cur->nTime) + (BASE_HEIGHT + 20) * 60});
        std::shared_ptr<const CBlock> blk1;
        for (int h = 1; h <= BASE_HEIGHT; ++h) {
            cur = tlac_core_env::make_regtest_block(*cur, h, {}, 0, 0, spk_ext, consensus);
            if (h == 1) blk1 = cur;
            RequireOk(init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr), "ProcessNewBlock init");
        }
        fork_blks[0] = cur;
        blk_to_id[cur->GetHash()] = 0;

        COutPoint e0{blk1->vtx[0]->GetHash(), 0};
        constexpr CAmount TX_FEE{10000};

        FlatSigningProvider ext_sp;
        ext_sp.keys.emplace(ext_pub.GetID(), ext_key);
        ext_sp.pubkeys.emplace(ext_pub.GetID(), ext_pub);
        std::map<COutPoint, Coin> e0_coins;
        e0_coins.emplace(e0, Coin{blk1->vtx[0]->vout[0], 1, true});

        CMutableTransaction mtx0;
        mtx0.vin.emplace_back(e0);
        mtx0.vout.emplace_back(5 * COIN, spk_pkh);
        mtx0.vout.emplace_back(45 * COIN - TX_FEE, spk_ext);
        std::map<int, bilingual_str> sign_errs0;
        RequireOk(SignTransaction(mtx0, &ext_sp, e0_coins, SignOptions{}, sign_errs0), "sign tx0");
        txs[0] = MakeTransactionRef(std::move(mtx0));

        CMutableTransaction mtx1;
        mtx1.vin.emplace_back(COutPoint{txs[0]->GetHash(), 0});
        mtx1.vout.emplace_back(3 * COIN, spk_wpkh);
        mtx1.vout.emplace_back(2 * COIN - TX_FEE, spk_ext);
        FlatSigningProvider sp;
        sp.keys.emplace(pubkey.GetID(), wallet_key);
        sp.pubkeys.emplace(pubkey.GetID(), pubkey);
        std::map<COutPoint, Coin> sign_coins;
        sign_coins.emplace(COutPoint{txs[0]->GetHash(), 0}, Coin{txs[0]->vout[0], 1, false});
        std::map<int, bilingual_str> sign_errs1;
        RequireOk(SignTransaction(mtx1, &sp, sign_coins, SignOptions{}, sign_errs1), "sign tx1");
        txs[1] = MakeTransactionRef(std::move(mtx1));

        CMutableTransaction mtx2;
        mtx2.vin.emplace_back(e0);
        mtx2.vout.emplace_back(4 * COIN, spk_pkh);
        mtx2.vout.emplace_back(46 * COIN - TX_FEE, spk_ext);
        std::map<int, bilingual_str> sign_errs2;
        RequireOk(SignTransaction(mtx2, &ext_sp, e0_coins, SignOptions{}, sign_errs2), "sign tx2");
        txs[2] = MakeTransactionRef(std::move(mtx2));

        fork_blks[1] = tlac_core_env::make_regtest_block(*fork_blks[0], BASE_HEIGHT + 1, {txs[0]}, TX_FEE, 1, spk_ext, consensus);
        fork_blks[2] = tlac_core_env::make_regtest_block(*fork_blks[1], BASE_HEIGHT + 2, {txs[1]}, TX_FEE, 2, spk_ext, consensus);
        fork_blks[3] = tlac_core_env::make_regtest_block(*fork_blks[0], BASE_HEIGHT + 1, {txs[2]}, TX_FEE, 3, spk_ext, consensus);
        fork_blks[4] = tlac_core_env::make_regtest_block(*fork_blks[3], BASE_HEIGHT + 2, {}, 0, 4, spk_ext, consensus);
        for (int i = 1; i < MAX_BLKS; ++i) blk_to_id[fork_blks[i]->GetHash()] = i;

        tlac_core_env::create_dirs(template_wallet_dir);
        wallet::DatabaseOptions db_opts;
        db_opts.require_create = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(template_wallet_dir, db_opts, db_status, db_err);
        RequireOk(db != nullptr, "MakeSQLiteDatabase tpl");
        {
            auto init_w = std::make_unique<wallet::CWallet>(init_node.chain.get(), "", std::move(db));
            LOCK(init_w->cs_wallet);
            init_w->m_keypool_size = 1;
            init_w->SetWalletFlag(wallet::WALLET_FLAG_DESCRIPTORS);
            FlatSigningProvider prov;
            std::string desc_err;
            auto descs = Parse("combo(" + EncodeSecret(wallet_key) + ")", prov, desc_err, false);
            RequireOk(descs.size() == 1, "Parse descriptor");
            wallet::WalletDescriptor wdesc(std::move(descs[0]), 1, 0, 1, 1);
            RequireOk(bool{init_w->AddWalletDescriptor(wdesc, prov, "", false)}, "AddWalletDescriptor");
            init_w->SetLastBlockProcessed(BASE_HEIGHT, fork_blks[0]->GetHash());
        }
        init_node.Stop(true);
    }

    void UnloadWallet(bool write_best, bool drain_signals)
    {
        if (!w) return;
        if (write_best) {
            WITH_LOCK(w->cs_wallet, w->WriteBestBlock());
        }
        if (drain_signals) {
            tlac_core_env::AutoFlushGuard g(node.runner);
            w->DisconnectChainNotifications();
        } else {
            tlac_core_env::AutoFlushGuard g(node.runner);
            w->DisconnectChainNotifications();
        }
        w.reset();
    }

    void OpenWallet()
    {
        wctx.args = &node.local_args;
        wctx.chain = node.chain.get();
        wallet::DatabaseOptions db_opts;
        db_opts.require_existing = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(run_wallet_dir, db_opts, db_status, db_err);
        RequireOk(db != nullptr, "MakeSQLiteDatabase run");
        bilingual_str load_err;
        std::vector<bilingual_str> load_warns;
        w = wallet::CWallet::LoadExisting(wctx, "", std::move(db), load_err, load_warns);
        RequireOk(w != nullptr, "CWallet::LoadExisting");
        WITH_LOCK(w->cs_wallet, w->chain().requestMempoolTransactions(*w));
    }

    ~CoreHarness()
    {
        UnloadWallet(false, true);
        node.Stop(false);
    }

    void Reset()
    {
        EnsureInit();
        UnloadWallet(false, true);
        node.Stop(false);
        tlac_core_env::copy_dir_sparse(template_node_dir, run_node_dir);
        tlac_core_env::copy_dir_sparse(template_wallet_dir, run_wallet_dir);
        flush_spy.blk_to_id = &blk_to_id;
        flush_spy.flushed_tip = 0;
        RequireOk(node.Start(run_node_dir, wc_node_opts(true, false, &flush_spy)), "node.Start run");
        RequireOk(!node.ctx.chainman->IsInitialBlockDownload(), "not in IBD");
        OpenWallet();
    }

    void Apply(const ActDesc& act)
    {
        if (act.kind == "AddMempool") {
            const CTransactionRef& tx = txs[act.arg];
            MempoolAcceptResult res = WITH_LOCK(::cs_main, return node.ctx.chainman->ProcessTransaction(tx));
            RequireOk(res.m_result_type == MempoolAcceptResult::ResultType::VALID, "ProcessTransaction");
        } else if (act.kind == "EvictMempool") {
            LOCK(node.ctx.mempool->cs);
            node.ctx.mempool->removeRecursive(*txs[act.arg], MemPoolRemovalReason::EXPIRY);
        } else if (act.kind == "ProcessBlock") {
            RequireOk(node.ctx.chainman->ProcessNewBlock(fork_blks[act.arg], true, true, nullptr), "ProcessNewBlock");
        } else if (act.kind == "InvalidateBlock") {
            CBlockIndex* pi = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[act.arg]->GetHash()));
            RequireOk(pi != nullptr, "LookupBlockIndex invalidate");
            BlockValidationState state;
            RequireOk(node.ctx.chainman->ActiveChainstate().InvalidateBlock(state, pi), "InvalidateBlock");
            RequireOk(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state), "ActivateBestChain after invalidate");
        } else if (act.kind == "ReconsiderBlock") {
            {
                LOCK(::cs_main);
                CBlockIndex* pi = node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[act.arg]->GetHash());
                RequireOk(pi != nullptr, "LookupBlockIndex reconsider");
                node.ctx.chainman->ActiveChainstate().ResetBlockFailureFlags(pi);
                node.ctx.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            RequireOk(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state), "ActivateBestChain after reconsider");
        } else if (act.kind == "FlushChainState") {
            LOCK(::cs_main);
            node.ctx.chainman->ActiveChainstate().ForceFlushStateToDisk();
        } else if (act.kind == "StepSignal") {
            if (node.runner) node.runner->step_one();
        } else if (act.kind == "SyncWallet") {
            tlac_core_env::AutoFlushGuard g(node.runner);
            node.chain->waitForNotifications();
        } else if (act.kind == "BlockUntilSynced") {
            tlac_core_env::AutoFlushGuard g(node.runner);
            w->BlockUntilSyncedToCurrentChain();
        } else if (act.kind == "ReloadWallet") {
            UnloadWallet(true, true);
            OpenWallet();
        }
        if (WC_ALLOW_ASYNC == 0 && node.ctx.validation_signals->CallbacksPending() > 0) {
            tlac_core_env::AutoFlushGuard g(node.runner);
            node.chain->waitForNotifications();
        }
    }

    ObsState Observe() const
    {
        ObsState o;
        {
            LOCK(::cs_main);
            for (int b = 0; b < MAX_BLKS; ++b) {
                const CBlockIndex* pi = node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[b]->GetHash());
                if (pi != nullptr) {
                    o.hdr_mask |= (1u << static_cast<unsigned>(b));
                    if ((pi->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) != 0) {
                        o.failed_mask |= (1u << static_cast<unsigned>(b));
                    }
                }
            }
            const CBlockIndex* t = node.ctx.chainman->ActiveTip();
            o.chain_tip = blk_to_id.at(t->GetBlockHash());
        }
        for (int i = 0; i < 3; ++i) {
            if (node.ctx.mempool->exists(txs[i]->GetHash())) {
                o.mp_mask |= (1u << static_cast<unsigned>(i));
            }
        }
        o.sig_q_len = node.ctx.validation_signals->CallbacksPending();
        o.flushed_tip = flush_spy.flushed_tip;
        {
            LOCK(w->cs_wallet);
            o.wallet_tip = blk_to_id.at(w->GetLastBlockHash());
            CBlockLocator loc;
            wallet::WalletBatch batch(w->GetDatabase());
            if (batch.ReadBestBlock(loc) && !loc.vHave.empty()) {
                auto it = blk_to_id.find(loc.vHave.front());
                if (it != blk_to_id.end()) o.disk_tip = it->second;
            }
            for (int i = 0; i < 3; ++i) {
                const wallet::CWalletTx* wtx = w->GetWalletTx(txs[i]->GetHash());
                if (!wtx) {
                    o.tx_state[i] = 0;
                    o.tx_blk[i] = -1;
                } else if (auto* conf = wtx->state<wallet::TxStateConfirmed>()) {
                    o.tx_state[i] = 3;
                    o.tx_blk[i] = blk_to_id.at(conf->confirmed_block_hash);
                } else if (auto* cfl = wtx->state<wallet::TxStateBlockConflicted>()) {
                    o.tx_state[i] = 4;
                    o.tx_blk[i] = blk_to_id.at(cfl->conflicting_block_hash);
                } else if (wtx->InMempool()) {
                    o.tx_state[i] = 2;
                    o.tx_blk[i] = -1;
                } else {
                    o.tx_state[i] = 1;
                    o.tx_blk[i] = -1;
                }
            }
        }
        wallet::Balance bal = wallet::GetBalance(*w);
        o.trusted_bal = static_cast<int>(bal.m_mine_trusted / COIN);
        o.untrusted_bal = static_cast<int>(bal.m_mine_untrusted_pending / COIN);
        return o;
    }
};

CoreHarness* g_core = nullptr;
VarIdx g_v;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

ActDesc ExtractAct(const tlac_v* vs)
{
    using namespace tlac_common;
    ActDesc a;
    tlac_v va = vs[g_v.act];
    tlac_v e1{};
    if (fcn_try_get_int(va, 1, &e1)) a.kind = as_str(e1);
    tlac_v e2{};
    if (tlac_v_len(va) >= 2 && fcn_try_get_int(va, 2, &e2)) a.arg = as_i32(e2);
    return a;
}

ObsState ExtractModel(const tlac_v* vs)
{
    using namespace tlac_common;
    ObsState o;
    o.hdr_mask = to_int_mask32(vs[g_v.hdr]);
    o.failed_mask = to_int_mask32(vs[g_v.failed]);
    o.chain_tip = as_i32(vs[g_v.chainTip]);
    o.mp_mask = to_int_mask32(vs[g_v.mp]);
    o.sig_q_len = tlac_v_len(vs[g_v.sigQ]);
    o.flushed_tip = as_i32(vs[g_v.flushedTip]);
    o.wallet_tip = as_i32(vs[g_v.walletTip]);
    o.disk_tip = as_i32(vs[g_v.diskTip]);
    for (int i = 0; i < 3; ++i) {
        tlac_v sv{}, bv{};
        if (fcn_try_get_int(vs[g_v.wTxState], i, &sv)) o.tx_state[i] = StateCode(as_cstr(sv));
        if (fcn_try_get_int(vs[g_v.wTxBlk], i, &bv)) o.tx_blk[i] = as_i32(bv);
    }
    tlac_v mo = vs[g_v.obs];
    o.trusted_bal = static_cast<int>(rec_int(mo, "tb"));
    o.untrusted_bal = static_cast<int>(rec_int(mo, "ub"));
    return o;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    (void)LockedPoolManager::Instance();
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.hdr = tlac_common::var_index("hdr");
    g_v.failed = tlac_common::var_index("failed");
    g_v.chainTip = tlac_common::var_index("chainTip");
    g_v.mp = tlac_common::var_index("mp");
    g_v.sigQ = tlac_common::var_index("sigQ");
    g_v.flushedTip = tlac_common::var_index("flushedTip");
    g_v.walletTip = tlac_common::var_index("walletTip");
    g_v.diskTip = tlac_common::var_index("diskTip");
    g_v.wTxState = tlac_common::var_index("wTxState");
    g_v.wTxBlk = tlac_common::var_index("wTxBlk");
    g_v.act = tlac_common::var_index("act");
    g_v.obs = tlac_common::var_index("obs");
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            CoreHarness& h = get_core();
            h.Reset();
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ObsState c_obs = h.Observe();
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                return tlac_common::mismatch(
                    false,
                    "walletchain init mismatch: core=(hdr=%u fail=%u ctip=%d mp=%u q=%zu ft=%d wtip=%d dtip=%d st=%d,%d,%d blk=%d,%d,%d bal=%d/%d) model=(hdr=%u fail=%u ctip=%d mp=%u q=%zu ft=%d wtip=%d dtip=%d st=%d,%d,%d blk=%d,%d,%d bal=%d/%d)",
                    c_obs.hdr_mask, c_obs.failed_mask, c_obs.chain_tip, c_obs.mp_mask, c_obs.sig_q_len, c_obs.flushed_tip, c_obs.wallet_tip, c_obs.disk_tip,
                    c_obs.tx_state[0], c_obs.tx_state[1], c_obs.tx_state[2], c_obs.tx_blk[0], c_obs.tx_blk[1], c_obs.tx_blk[2], c_obs.trusted_bal, c_obs.untrusted_bal,
                    m_obs.hdr_mask, m_obs.failed_mask, m_obs.chain_tip, m_obs.mp_mask, m_obs.sig_q_len, m_obs.flushed_tip, m_obs.wallet_tip, m_obs.disk_tip,
                    m_obs.tx_state[0], m_obs.tx_state[1], m_obs.tx_state[2], m_obs.tx_blk[0], m_obs.tx_blk[1], m_obs.tx_blk[2], m_obs.trusted_bal, m_obs.untrusted_bal);
            }
            return true;
        },
        [](const char* act_name, size_t step_idx) {
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ActDesc act = ExtractAct(vs.data());
            CoreHarness& h = get_core();
            h.Apply(act);
            ObsState c_obs = h.Observe();
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                return tlac_common::mismatch(
                    false,
                    "walletchain mismatch step %zu (%s/%s %d): core=(hdr=%u fail=%u ctip=%d mp=%u q=%zu ft=%d wtip=%d dtip=%d st=%d,%d,%d blk=%d,%d,%d bal=%d/%d) model=(hdr=%u fail=%u ctip=%d mp=%u q=%zu ft=%d wtip=%d dtip=%d st=%d,%d,%d blk=%d,%d,%d bal=%d/%d)",
                    step_idx, act_name ? act_name : "", act.kind.c_str(), act.arg,
                    c_obs.hdr_mask, c_obs.failed_mask, c_obs.chain_tip, c_obs.mp_mask, c_obs.sig_q_len, c_obs.flushed_tip, c_obs.wallet_tip, c_obs.disk_tip,
                    c_obs.tx_state[0], c_obs.tx_state[1], c_obs.tx_state[2], c_obs.tx_blk[0], c_obs.tx_blk[1], c_obs.tx_blk[2], c_obs.trusted_bal, c_obs.untrusted_bal,
                    m_obs.hdr_mask, m_obs.failed_mask, m_obs.chain_tip, m_obs.mp_mask, m_obs.sig_q_len, m_obs.flushed_tip, m_obs.wallet_tip, m_obs.disk_tip,
                    m_obs.tx_state[0], m_obs.tx_state[1], m_obs.tx_state[2], m_obs.tx_blk[0], m_obs.tx_blk[1], m_obs.tx_blk[2], m_obs.trusted_bal, m_obs.untrusted_bal);
            }
            return true;
        },
        cleanup_all);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    CoreHarness& h = get_core();
    std::array<tlac_v, 32> vs{};
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            h.Reset();
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            if (!(h.Observe() == ExtractModel(vs.data()))) std::abort();
        },
        [&](const char*, size_t step_idx) {
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ActDesc act = ExtractAct(vs.data());
            h.Apply(act);
            if (!(h.Observe() == ExtractModel(vs.data()))) {
                tlac_common::mismatch(true, "walletchain fuzz mismatch step %zu (%s)", step_idx, act.kind.c_str());
            }
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
