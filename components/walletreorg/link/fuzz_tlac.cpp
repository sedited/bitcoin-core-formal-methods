#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <functional>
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
#include <util/time.h>
#include <util/translation.h>
#include <validation.h>
#include <wallet/receive.h>
#include <wallet/scriptpubkeyman.h>
#include <wallet/sqlite.h>
#include <wallet/transaction.h>
#include <wallet/wallet.h>
#include <wallet/walletdb.h>
#include "../../../tools/fuzz_core_node_env.h"

const TranslateFn G_TRANSLATION_FUN{nullptr};
const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"walletreorg_fuzz_tlac"};
};

namespace {

constexpr int BASE_HEIGHT{101};
constexpr size_t MAX_STEPS{16};

struct OpDesc {
    std::string kind;
    int a{0};
    int b{0};
};

struct ObsState {
    int tip{0};
    std::array<int, 3> tx_state{};
    std::array<int, 3> tx_height{};
    int trusted_bal{0};
    int untrusted_bal{0};
    int txn_active{0};
    std::array<int, 2> vis_kv{};
    int ret{0};
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int tip{-1};
    int txState{-1};
    int txHeight{-1};
    int txnActive{-1};
    int obs{-1};
    int lastOp{-1};
};

int state_code(const char* s)
{
    if (std::strcmp(s, "NONE") == 0) return 0;
    if (std::strcmp(s, "INACTIVE") == 0) return 1;
    if (std::strcmp(s, "IN_MEMPOOL") == 0) return 2;
    if (std::strcmp(s, "CONFIRMED") == 0) return 3;
    if (std::strcmp(s, "CONFLICTED") == 0) return 4;
    if (std::strcmp(s, "ABANDONED") == 0) return 5;
    std::abort();
}

tlac_core_env::NodeEnvOptions wr_node_opts()
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.script_cache_bytes = 1_MiB;
    opts.sig_cache_bytes = 1_MiB;
    opts.make_chain_interface = true;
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
    int ret{0};
    std::array<std::shared_ptr<const CBlock>, 4> fork_blks;
    std::map<uint256, int> blk_to_id;
    tlac_core_env::CoreNodeEnv node;
    std::unique_ptr<wallet::CWallet> w;
    std::unique_ptr<wallet::DatabaseBatch> kv_batch;
    bool initialized{false};

    void EnsureInit()
    {
        if (initialized) return;
        initialized = true;
        LogInstance().DisableLogging();
        SelectParams(ChainType::REGTEST);
        root = fs::PathFromString(tlac_common::init_pid_tmp("wr_tlac"));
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
        Assert(init_node.Start(template_node_dir, wr_node_opts()));
        const auto& consensus = init_node.params->GetConsensus();
        std::shared_ptr<const CBlock> cur = std::make_shared<const CBlock>(init_node.params->GenesisBlock());
        std::shared_ptr<const CBlock> blk1;
        for (int h = 1; h <= BASE_HEIGHT; ++h) {
            cur = tlac_core_env::make_regtest_block(*cur, h, {}, 0, 0, spk_ext, consensus);
            if (h == 1) blk1 = cur;
            Assert(init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr));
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
        mtx0.vout.emplace_back(10 * COIN, spk_pkh);
        mtx0.vout.emplace_back(40 * COIN - TX_FEE, spk_ext);
        std::map<int, bilingual_str> sign_errs0;
        Assert(SignTransaction(mtx0, &ext_sp, e0_coins, SignOptions{}, sign_errs0));
        txs[0] = MakeTransactionRef(std::move(mtx0));

        CMutableTransaction mtx1;
        mtx1.vin.emplace_back(COutPoint{txs[0]->GetHash(), 0});
        mtx1.vout.emplace_back(6 * COIN, spk_wpkh);
        mtx1.vout.emplace_back(4 * COIN - TX_FEE, spk_ext);
        FlatSigningProvider sp;
        sp.keys.emplace(pubkey.GetID(), wallet_key);
        sp.pubkeys.emplace(pubkey.GetID(), pubkey);
        std::map<COutPoint, Coin> sign_coins;
        sign_coins.emplace(COutPoint{txs[0]->GetHash(), 0}, Coin{txs[0]->vout[0], 1, false});
        std::map<int, bilingual_str> sign_errs;
        Assert(SignTransaction(mtx1, &sp, sign_coins, SignOptions{}, sign_errs));
        txs[1] = MakeTransactionRef(std::move(mtx1));

        CMutableTransaction mtx2;
        mtx2.vin.emplace_back(e0);
        mtx2.vout.emplace_back(7 * COIN, spk_pkh);
        mtx2.vout.emplace_back(43 * COIN - TX_FEE, spk_ext);
        std::map<int, bilingual_str> sign_errs2;
        Assert(SignTransaction(mtx2, &ext_sp, e0_coins, SignOptions{}, sign_errs2));
        txs[2] = MakeTransactionRef(std::move(mtx2));

        fork_blks[1] = tlac_core_env::make_regtest_block(*fork_blks[0], BASE_HEIGHT + 1, {txs[0]}, TX_FEE, 1, spk_ext, consensus);
        fork_blks[2] = tlac_core_env::make_regtest_block(*fork_blks[1], BASE_HEIGHT + 2, {txs[1]}, TX_FEE, 2, spk_ext, consensus);
        fork_blks[3] = tlac_core_env::make_regtest_block(*fork_blks[0], BASE_HEIGHT + 1, {txs[2]}, TX_FEE, 3, spk_ext, consensus);
        for (int i = 1; i < 4; ++i) blk_to_id[fork_blks[i]->GetHash()] = i;

        tlac_core_env::create_dirs(template_wallet_dir);
        wallet::DatabaseOptions db_opts;
        db_opts.require_create = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(template_wallet_dir, db_opts, db_status, db_err);
        Assert(db != nullptr);
        {
            auto init_w = std::make_unique<wallet::CWallet>(init_node.chain.get(), "", std::move(db));
            LOCK(init_w->cs_wallet);
            init_w->m_keypool_size = 1;
            init_w->SetWalletFlag(wallet::WALLET_FLAG_DESCRIPTORS);
            FlatSigningProvider prov;
            std::string desc_err;
            auto descs = Parse("combo(" + EncodeSecret(wallet_key) + ")", prov, desc_err, false);
            Assert(descs.size() == 1);
            wallet::WalletDescriptor wdesc(std::move(descs[0]), 0, 0, 1, 1);
            Assert(init_w->AddWalletDescriptor(wdesc, prov, "", false));
            init_w->SetLastBlockProcessed(BASE_HEIGHT, fork_blks[0]->GetHash());
        }
        init_node.Stop(true);
    }

    void CloseWallet()
    {
        kv_batch.reset();
        w.reset();
    }

    void OpenWallet()
    {
        CloseWallet();
        wallet::DatabaseOptions db_opts;
        db_opts.require_existing = true;
        db_opts.use_unsafe_sync = true;
        wallet::DatabaseStatus db_status;
        bilingual_str db_err;
        auto db = wallet::MakeSQLiteDatabase(run_wallet_dir, db_opts, db_status, db_err);
        Assert(db != nullptr);
        w = std::make_unique<wallet::CWallet>(node.chain.get(), "", std::move(db));
        bilingual_str load_err;
        std::vector<bilingual_str> load_warns;
        Assert(w->PopulateWalletFromDB(load_err, load_warns) == wallet::DBErrors::LOAD_OK);
        int cur_h = 0;
        uint256 cur_hash;
        {
            LOCK(::cs_main);
            const CBlockIndex* t = node.ctx.chainman->ActiveTip();
            cur_h = t->nHeight;
            cur_hash = t->GetBlockHash();
        }
        {
            LOCK(w->cs_wallet);
            w->SetLastBlockProcessed(cur_h, cur_hash);
            w->chain().requestMempoolTransactions(*w);
        }
        kv_batch = w->GetDatabase().MakeBatch();
        Assert(kv_batch != nullptr);
    }

    ~CoreHarness()
    {
        CloseWallet();
        node.Stop(false);
    }

    void Reset()
    {
        EnsureInit();
        ret = 0;
        CloseWallet();
        node.Stop(false);
        tlac_core_env::copy_dir_sparse(template_node_dir, run_node_dir);
        tlac_core_env::copy_dir_sparse(template_wallet_dir, run_wallet_dir);
        Assert(node.Start(run_node_dir, wr_node_opts()));
        OpenWallet();
    }

    interfaces::BlockInfo MakeBlockInfo(const CBlockIndex* pi, const CBlock* data) const
    {
        interfaces::BlockInfo bi{*pi->phashBlock};
        bi.prev_hash = pi->pprev ? pi->pprev->phashBlock : nullptr;
        bi.height = pi->nHeight;
        bi.chain_time_max = pi->GetBlockTimeMax();
        bi.data = data;
        return bi;
    }

    void Apply(const OpDesc& op)
    {
        ret = 0;
        if (op.kind == "add_mempool") {
            const CTransactionRef& tx = txs[op.a];
            MempoolAcceptResult res = WITH_LOCK(::cs_main, return node.ctx.chainman->ProcessTransaction(tx));
            if (res.m_result_type != MempoolAcceptResult::ResultType::VALID) {
                std::fprintf(stderr, "ProcessTransaction failed for tx%d: %s\n", op.a, res.m_state.ToString().c_str());
                std::abort();
            }
            w->transactionAddedToMempool(tx);
        } else if (op.kind == "evict_mempool") {
            std::array<bool, 3> before{};
            for (int i = 0; i < 3; ++i) before[i] = node.ctx.mempool->exists(txs[i]->GetHash());
            {
                LOCK(node.ctx.mempool->cs);
                node.ctx.mempool->removeRecursive(*txs[op.a], MemPoolRemovalReason::EXPIRY);
            }
            for (int i = 0; i < 3; ++i) {
                if (before[i] && !node.ctx.mempool->exists(txs[i]->GetHash())) {
                    w->transactionRemovedFromMempool(txs[i], MemPoolRemovalReason::EXPIRY);
                }
            }
        } else if (op.kind == "connect") {
            int b = op.a;
            std::array<bool, 3> mp_before{};
            for (int i = 0; i < 3; ++i) mp_before[i] = node.ctx.mempool->exists(txs[i]->GetHash());
            CBlockIndex* pi = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[b]->GetHash()));
            if (pi == nullptr) {
                Assert(node.ctx.chainman->ProcessNewBlock(fork_blks[b], true, true, nullptr));
                pi = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[b]->GetHash()));
            } else {
                BlockValidationState state;
                {
                    LOCK(::cs_main);
                    node.ctx.chainman->ActiveChainstate().ResetBlockFailureFlags(pi);
                }
                if (b == 1) {
                    CBlockIndex* pi2 = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[2]->GetHash()));
                    if (pi2 != nullptr) {
                        node.ctx.chainman->ActiveChainstate().InvalidateBlock(state, pi2);
                    }
                }
                Assert(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state));
            }
            int blk_tx = (b == 1) ? 0 : (b == 2 ? 1 : 2);
            for (int i = 0; i < 3; ++i) {
                if (i != blk_tx && mp_before[i] && !node.ctx.mempool->exists(txs[i]->GetHash())) {
                    w->transactionRemovedFromMempool(txs[i], MemPoolRemovalReason::CONFLICT);
                }
            }
            interfaces::BlockInfo bi = WITH_LOCK(::cs_main, return MakeBlockInfo(pi, fork_blks[b].get()));
            w->blockConnected(kernel::ChainstateRole{}, bi);
        } else if (op.kind == "disconnect") {
            int b = op.a;
            int dt = (b == 1) ? 0 : (b == 2 ? 1 : 2);
            std::array<bool, 3> mp_before{};
            for (int i = 0; i < 3; ++i) mp_before[i] = node.ctx.mempool->exists(txs[i]->GetHash());
            CBlockIndex* pi = WITH_LOCK(::cs_main, return node.ctx.chainman->m_blockman.LookupBlockIndex(fork_blks[b]->GetHash()));
            Assert(pi != nullptr);
            interfaces::BlockInfo bi = WITH_LOCK(::cs_main, return MakeBlockInfo(pi, fork_blks[b].get()));
            BlockValidationState state;
            Assert(node.ctx.chainman->ActiveChainstate().InvalidateBlock(state, pi));
            Assert(node.ctx.chainman->ActiveChainstate().ActivateBestChain(state));
            w->blockDisconnected(bi);
            {
                LOCK(node.ctx.mempool->cs);
                for (size_t i = 1; i < fork_blks[b]->vtx.size(); ++i) {
                    if (node.ctx.mempool->exists(fork_blks[b]->vtx[i]->GetHash())) {
                        node.ctx.mempool->removeRecursive(*fork_blks[b]->vtx[i], MemPoolRemovalReason::REORG);
                    }
                }
            }
            for (int i = 0; i < 3; ++i) {
                if (i != dt && mp_before[i] && !node.ctx.mempool->exists(txs[i]->GetHash())) {
                    w->transactionRemovedFromMempool(txs[i], MemPoolRemovalReason::REORG);
                }
            }
        } else if (op.kind == "abandon") {
            ret = w->AbandonTransaction(txs[op.a]->GetHash()) ? 1 : 0;
        } else if (op.kind == "txn_begin") {
            Assert(kv_batch->TxnBegin());
        } else if (op.kind == "batch_write") {
            Assert(kv_batch->Write(std::make_pair(std::string("wr_kv"), op.a), op.b));
        } else if (op.kind == "txn_commit") {
            Assert(kv_batch->TxnCommit());
        } else if (op.kind == "txn_abort") {
            Assert(kv_batch->TxnAbort());
        } else if (op.kind == "reload") {
            OpenWallet();
        }
    }

    ObsState Observe() const
    {
        ObsState o;
        {
            LOCK(::cs_main);
            const CBlockIndex* t = node.ctx.chainman->ActiveTip();
            o.tip = blk_to_id.at(t->GetBlockHash());
        }
        {
            LOCK(w->cs_wallet);
            for (int i = 0; i < 3; ++i) {
                const wallet::CWalletTx* wtx = w->GetWalletTx(txs[i]->GetHash());
                if (!wtx) {
                    o.tx_state[i] = 0;
                    o.tx_height[i] = -1;
                } else if (auto* conf = wtx->state<wallet::TxStateConfirmed>()) {
                    o.tx_state[i] = 3;
                    o.tx_height[i] = conf->confirmed_block_height - BASE_HEIGHT;
                } else if (auto* cfl = wtx->state<wallet::TxStateBlockConflicted>()) {
                    o.tx_state[i] = 4;
                    o.tx_height[i] = cfl->conflicting_block_height - BASE_HEIGHT;
                } else if (wtx->InMempool()) {
                    o.tx_state[i] = 2;
                    o.tx_height[i] = -1;
                } else if (wtx->isAbandoned()) {
                    o.tx_state[i] = 5;
                    o.tx_height[i] = -1;
                } else {
                    o.tx_state[i] = 1;
                    o.tx_height[i] = -1;
                }
            }
        }
        wallet::Balance bal = wallet::GetBalance(*w);
        o.trusted_bal = static_cast<int>(bal.m_mine_trusted / COIN);
        o.untrusted_bal = static_cast<int>(bal.m_mine_untrusted_pending / COIN);
        o.txn_active = kv_batch->HasActiveTxn() ? 1 : 0;
        o.ret = ret;
        for (int k = 0; k < 2; ++k) {
            int val = 0;
            if (kv_batch->Read(std::make_pair(std::string("wr_kv"), k), val)) {
                o.vis_kv[k] = val;
            } else {
                o.vis_kv[k] = 0;
            }
        }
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

OpDesc ExtractOp(const tlac_v* vs)
{
    using namespace tlac_common;
    OpDesc op;
    tlac_v r = vs[g_v.lastOp];
    tlac_v f{};
    if (rec_try_get(r, "kind", &f)) op.kind = as_str(f);
    if (rec_try_get(r, "a", &f)) op.a = as_i32(f);
    if (rec_try_get(r, "b", &f)) op.b = as_i32(f);
    return op;
}

ObsState ExtractModel(const tlac_v* vs)
{
    using namespace tlac_common;
    ObsState o;
    o.tip = as_i32(vs[g_v.tip]);
    for (int i = 0; i < 3; ++i) {
        tlac_v sv{}, hv{};
        if (fcn_try_get_int(vs[g_v.txState], i, &sv)) o.tx_state[i] = state_code(as_cstr(sv));
        if (fcn_try_get_int(vs[g_v.txHeight], i, &hv)) o.tx_height[i] = as_i32(hv);
    }
    tlac_v mo = vs[g_v.obs];
    o.trusted_bal = static_cast<int>(rec_int(mo, "tb"));
    o.untrusted_bal = static_cast<int>(rec_int(mo, "ub"));
    o.txn_active = as_bool(vs[g_v.txnActive]) ? 1 : 0;
    tlac_v kv_src = rec_get(mo, "kv");
    for (int k = 0; k < 2; ++k) {
        tlac_v vv{};
        if (fcn_try_get_int(kv_src, k, &vv)) o.vis_kv[k] = as_i32(vv);
    }
    OpDesc op = ExtractOp(vs);
    if (op.kind == "abandon") o.ret = op.b;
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
    g_v.tip = tlac_common::var_index("tip");
    g_v.txState = tlac_common::var_index("txState");
    g_v.txHeight = tlac_common::var_index("txHeight");
    g_v.txnActive = tlac_common::var_index("txnActive");
    g_v.obs = tlac_common::var_index("obs");
    g_v.lastOp = tlac_common::var_index("lastOp");
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            CoreHarness& h = get_core();
            h.Reset();
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            if (!(h.Observe() == ExtractModel(vs.data()))) {
                return tlac_common::mismatch(false, "walletreorg init mismatch");
            }
            return true;
        },
        [](const char* act_name, size_t step_idx) {
            std::array<tlac_v, 32> vs{};
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            OpDesc op = ExtractOp(vs.data());
            CoreHarness& h = get_core();
            h.Apply(op);
            ObsState c_obs = h.Observe();
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                return tlac_common::mismatch(
                    false,
                    "walletreorg mismatch step %zu (%s/%s %d,%d): core=(tip=%d st=%d,%d,%d h=%d,%d,%d bal=%d/%d txn=%d kv=%d,%d) model=(tip=%d st=%d,%d,%d h=%d,%d,%d bal=%d/%d txn=%d kv=%d,%d)",
                    step_idx, act_name ? act_name : "", op.kind.c_str(), op.a, op.b,
                    c_obs.tip, c_obs.tx_state[0], c_obs.tx_state[1], c_obs.tx_state[2],
                    c_obs.tx_height[0], c_obs.tx_height[1], c_obs.tx_height[2],
                    c_obs.trusted_bal, c_obs.untrusted_bal, c_obs.txn_active, c_obs.vis_kv[0], c_obs.vis_kv[1],
                    m_obs.tip, m_obs.tx_state[0], m_obs.tx_state[1], m_obs.tx_state[2],
                    m_obs.tx_height[0], m_obs.tx_height[1], m_obs.tx_height[2],
                    m_obs.trusted_bal, m_obs.untrusted_bal, m_obs.txn_active, m_obs.vis_kv[0], m_obs.vis_kv[1]);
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
            OpDesc op = ExtractOp(vs.data());
            h.Apply(op);
            if (!(h.Observe() == ExtractModel(vs.data()))) {
                tlac_common::mismatch(true, "walletreorg fuzz mismatch step %zu (%s)", step_idx, op.kind.c_str());
            }
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
