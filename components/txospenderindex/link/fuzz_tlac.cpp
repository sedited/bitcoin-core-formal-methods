#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <ios>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <system_error>
#include <tuple>
#include <utility>
#include <vector>

#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/siphash.h>
#include <flatfile.h>
#include <index/disktxpos.h>
#include <interfaces/chain.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <logging.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/task_runner.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <dbwrapper.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <validation.h>
#include <index/base.h>
#include <index/txospenderindex.h>
#undef protected
#undef private

#include "../../../tools/fuzz_index_fixtures.h"

extern const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
extern const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"txospenderindex_fuzz_tlac"};
};

#ifndef TSI_N
#define TSI_N 5
#endif

namespace {

using namespace tlac_common;

constexpr int CFG_N = TSI_N;
constexpr int BASE_HEIGHT = 104;
constexpr int NUM_OUTPOINTS = 7;
constexpr size_t MAX_STEPS = 24;
constexpr uint8_t LOCAL_DB_PREFIX{'s'};

struct LocalDBKey {
    uint64_t hash{0};
    CDiskTxPos pos;

    SERIALIZE_METHODS(LocalDBKey, obj)
    {
        uint8_t prefix{LOCAL_DB_PREFIX};
        READWRITE(prefix);
        if (prefix != LOCAL_DB_PREFIX) {
            throw std::ios_base::failure("bad prefix");
        }
        READWRITE(obj.hash);
        READWRITE(obj.pos);
    }
};

tlac_core_env::NodeEnvOptions tsi_node_opts()
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.signals = tlac_core_env::SignalMode::IMMEDIATE;
    opts.worker_threads_num = 0;
    opts.sync_signals_after_load = true;
    return opts;
}

struct BlockFixtures : tlac_index_fx::IndexBlockSet<CFG_N> {
    std::array<std::map<Txid, int>, CFG_N> tx_to_idx;
    std::array<COutPoint, NUM_OUTPOINTS> outpoints;

    void Build(const std::shared_ptr<const CBlock>& base_tip, const std::array<COutPoint, 4>& cb_outs, const Consensus::Params& consensus)
    {
        const CScript spk = CScript() << OP_TRUE;
        outpoints[0] = COutPoint{};
        outpoints[1] = cb_outs[0];
        outpoints[2] = cb_outs[1];
        outpoints[3] = cb_outs[2];
        outpoints[4] = cb_outs[3];

        blocks[0] = base_tip;

        CMutableTransaction m1a;
        m1a.vin.emplace_back(outpoints[1]);
        m1a.vin.emplace_back(outpoints[2]);
        m1a.vout.emplace_back(40 * COIN, spk);
        m1a.vout.emplace_back(59 * COIN, spk);
        CTransactionRef tx1a = MakeTransactionRef(std::move(m1a));
        outpoints[5] = COutPoint{tx1a->GetHash(), 0};
        outpoints[6] = COutPoint{tx1a->GetHash(), 1};

        CMutableTransaction m1b;
        m1b.vin.emplace_back(outpoints[5]);
        m1b.vout.emplace_back(39 * COIN, spk);
        CTransactionRef tx1b = MakeTransactionRef(std::move(m1b));

        blocks[1] = tlac_core_env::make_regtest_block(*blocks[0], BASE_HEIGHT + 1, {tx1a, tx1b}, 2 * COIN, 11, spk, consensus);

        CMutableTransaction m2a;
        m2a.vin.emplace_back(outpoints[3]);
        m2a.vin.emplace_back(outpoints[4]);
        m2a.vout.emplace_back(99 * COIN, spk);
        CTransactionRef tx2a = MakeTransactionRef(std::move(m2a));
        blocks[2] = tlac_core_env::make_regtest_block(*blocks[1], BASE_HEIGHT + 2, {tx2a}, 1 * COIN, 12, spk, consensus);

        CMutableTransaction m3a;
        m3a.vin.emplace_back(outpoints[4]);
        m3a.vout.emplace_back(49 * COIN, spk);
        CTransactionRef tx3a = MakeTransactionRef(std::move(m3a));
        blocks[3] = tlac_core_env::make_regtest_block(*blocks[1], BASE_HEIGHT + 2, {tx3a}, 1 * COIN, 21, spk, consensus);

        CMutableTransaction m4a;
        m4a.vin.emplace_back(outpoints[6]);
        m4a.vout.emplace_back(58 * COIN, spk);
        CTransactionRef tx4a = MakeTransactionRef(std::move(m4a));
        blocks[4] = tlac_core_env::make_regtest_block(*blocks[3], BASE_HEIGHT + 3, {tx4a}, 1 * COIN, 22, spk, consensus);

        PopulateHashMap();
        for (int b = 0; b < CFG_N; ++b) {
            tx_to_idx[b].clear();
            for (size_t t = 0; t < blocks[b]->vtx.size(); ++t) {
                tx_to_idx[b][blocks[b]->vtx[t]->GetHash()] = static_cast<int>(t);
            }
        }
    }

    int MapTxIdx(int blk, const Txid& txid) const
    {
        if (blk < 0 || blk >= CFG_N) return -1;
        auto it = tx_to_idx[blk].find(txid);
        return (it == tx_to_idx[blk].end()) ? -1 : it->second;
    }
};

struct VarIdx {
    int chainBlocks = -1;
    int chainTip = -1;
    int flushedTip = -1;
    int initialized = -1;
    int synced = -1;
    int bestBlock = -1;
    int dbBestBlock = -1;
    int spenderEntries = -1;
    int lookupSpender = -1;
    int restarts = -1;
};

struct CoreHarness {
    fs::path root;
    fs::path template_dir;
    fs::path run_base;
    fs::path run_net;
    tlac_core_env::CoreNodeEnv node;
    std::unique_ptr<TxoSpenderIndex> idx;
    BlockFixtures fx;
    bool base_ready{false};
    int restarts{0};

    ~CoreHarness()
    {
        Teardown();
        cleanup_pid_tmp();
    }

    void EnsureInit()
    {
        if (base_ready) return;
        base_ready = true;
        LogInstance().DisableLogging();
        SelectParams(ChainType::REGTEST);
        root = fs::PathFromString(init_pid_tmp("tsi_tlac"));
        template_dir = root / "tpl_regtest";
        run_base = root / "run";
        run_net = run_base / "regtest";
        tlac_core_env::create_dirs(run_base);
        gArgs.ForceSetArg("-datadir", fs::PathToString(run_base));
        gArgs.ClearPathCache();

        tlac_core_env::CoreNodeEnv init_node;
        if (!init_node.Start(template_dir, tsi_node_opts())) std::abort();
        const auto& consensus = init_node.params->GetConsensus();
        const CScript spk = CScript() << OP_TRUE;
        std::shared_ptr<const CBlock> cur = std::make_shared<const CBlock>(init_node.params->GenesisBlock());
        std::array<COutPoint, 4> cb_outs{};
        for (int h = 1; h <= BASE_HEIGHT; ++h) {
            cur = tlac_core_env::make_regtest_block(*cur, h, {}, 0, 0, spk, consensus);
            if (h >= 1 && h <= 4) {
                cb_outs[static_cast<size_t>(h - 1)] = COutPoint{cur->vtx[0]->GetHash(), 0};
            }
            if (!init_node.ctx.chainman->ProcessNewBlock(cur, true, true, nullptr)) std::abort();
        }
        fx.Build(cur, cb_outs, consensus);
        init_node.Stop(true);
    }

    void Teardown()
    {
        tlac_index_fx::stop_index(idx);
        node.Stop(false);
    }

    void Reset()
    {
        EnsureInit();
        Teardown();
        tlac_core_env::copy_dir(template_dir, run_net);
        if (!node.Start(run_net, tsi_node_opts())) std::abort();
        idx = std::make_unique<TxoSpenderIndex>(
            interfaces::MakeChain(node.ctx),
            1 << 16,
            false,
            true);
        restarts = 0;
    }

    bool Step(const char* act)
    {
        if (std::strcmp(act, "InitIndex") == 0) {
            if (!idx->Init()) return false;
            return true;
        }
        if (std::strcmp(act, "SyncIndex") == 0) {
            idx->Sync();
            return true;
        }
        if (std::strncmp(act, "ConnectBlock_", 13) == 0) {
            int b = std::atoi(act + 13);
            if (b < 1 || b >= CFG_N) return false;
            return tlac_index_fx::connect_block_and_sync(node.ctx, fx.blocks[b]);
        }
        if (std::strcmp(act, "FlushChainState") == 0) {
            tlac_index_fx::flush_chainstate_and_sync(node.ctx);
            return true;
        }
        if (std::strcmp(act, "RestartIndex") == 0) {
            tlac_index_fx::stop_index(idx);
            idx = std::make_unique<TxoSpenderIndex>(
                interfaces::MakeChain(node.ctx),
                1 << 16,
                false,
                false);
            if (!idx->Init()) return false;
            ++restarts;
            return true;
        }
        return false;
    }
};

CoreHarness* g_core = nullptr;
VarIdx g_v;
bool g_initialized = false;

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    std::atexit(cleanup_core);
    init_model();
    g_v.chainBlocks = var_index("chainBlocks");
    g_v.chainTip = var_index("chainTip");
    g_v.flushedTip = var_index("flushedTip");
    g_v.initialized = var_index("initialized");
    g_v.synced = var_index("synced");
    g_v.bestBlock = var_index("bestBlock");
    g_v.dbBestBlock = var_index("dbBestBlock");
    g_v.spenderEntries = var_index("spenderEntries");
    g_v.lookupSpender = var_index("lookupSpender");
    g_v.restarts = var_index("restarts");
}

bool verify_refinement(CoreHarness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    ChainstateManager& cm = *Assert(h.node.ctx.chainman);
    const std::string idx_name = h.idx->GetName();
    auto snap = tlac_index_fx::observe_chain<CFG_N>(cm, h.fx, &idx_name);
    int c_chain_tip = snap.chain_tip;
    int c_flushed_tip = snap.flushed_tip;
    uint32_t c_chain_blocks = snap.chain_blocks;
    bool has_prune_lock = snap.has_prune_lock;

    if (h.idx->AllowPrune() || has_prune_lock) {
        return mismatch(abort_on_mismatch, "tsi prune violation step %zu (%s): allow=%d lock=%d",
                        step, act, (int)h.idx->AllowPrune(), (int)has_prune_lock);
    }

    std::pair<uint64_t, uint64_t> db_siphash_key{};
    if (!h.idx->m_db->Exists("siphash_key") ||
        !h.idx->m_db->Read("siphash_key", db_siphash_key) ||
        db_siphash_key != h.idx->m_siphash_key) {
        return mismatch(abort_on_mismatch, "tsi siphash_key violation step %zu (%s)", step, act);
    }

    bool c_init = h.idx->m_init.load();
    bool c_synced = h.idx->m_synced.load();
    int c_best = h.fx.MapIndex(h.idx->m_best_block_index.load());
    int c_db_best = tlac_index_fx::read_db_best(h.idx.get(), h.fx);

    uint32_t m_chain_blocks = to_int_mask32(vs[g_v.chainBlocks]);
    int m_chain_tip = as_i32(vs[g_v.chainTip]);
    int m_flushed_tip = as_i32(vs[g_v.flushedTip]);
    bool m_init = as_bool(vs[g_v.initialized]);
    bool m_synced = as_bool(vs[g_v.synced]);
    int m_best = as_i32(vs[g_v.bestBlock]);
    int m_db_best = as_i32(vs[g_v.dbBestBlock]);
    int m_restarts = as_i32(vs[g_v.restarts]);

    if (c_chain_blocks != m_chain_blocks || c_chain_tip != m_chain_tip ||
        c_flushed_tip != m_flushed_tip || c_init != m_init ||
        c_synced != m_synced || c_best != m_best ||
        c_db_best != m_db_best || h.restarts != m_restarts) {
        return mismatch(abort_on_mismatch,
                        "tsi state mismatch step %zu (%s): core=(cb=%u tip=%d fl=%d in=%d sy=%d bb=%d db=%d rs=%d) "
                        "model=(cb=%u tip=%d fl=%d in=%d sy=%d bb=%d db=%d rs=%d)",
                        step, act,
                        c_chain_blocks, c_chain_tip, c_flushed_tip, (int)c_init, (int)c_synced, c_best, c_db_best, h.restarts,
                        m_chain_blocks, m_chain_tip, m_flushed_tip, (int)m_init, (int)m_synced, m_best, m_db_best, m_restarts);
    }

    std::map<uint64_t, int> prefix_to_u;
    for (int u = 0; u < NUM_OUTPOINTS; ++u) {
        uint64_t p = PresaltedSipHasher(h.idx->m_siphash_key.first, h.idx->m_siphash_key.second)(
            h.fx.outpoints[u].hash.ToUint256(), h.fx.outpoints[u].n);
        prefix_to_u[p] = u;
    }

    std::set<std::tuple<int, int, int>> c_entries;
    {
        std::unique_ptr<CDBIterator> it(h.idx->m_db->NewIterator());
        LocalDBKey k;
        for (it->Seek(LOCAL_DB_PREFIX); it->Valid(); it->Next()) {
            auto raw = it->GetKeyImpl();
            if (raw.empty() || static_cast<uint8_t>(raw[0]) != LOCAL_DB_PREFIX) break;
            if ((raw.size() == 11 || raw.size() == 12) && std::memcmp(raw.data(), "siphash_key", 11) == 0) continue;
            if (!it->GetKey(k)) {
                return mismatch(abort_on_mismatch, "tsi db key decode failed step %zu (%s)", step, act);
            }
            auto pit = prefix_to_u.find(k.hash);
            if (pit == prefix_to_u.end()) {
                return mismatch(abort_on_mismatch, "tsi unknown db hash prefix step %zu (%s)", step, act);
            }
            auto rd = h.idx->ReadTransaction(k.pos);
            if (!rd.has_value()) {
                return mismatch(abort_on_mismatch, "tsi ReadTransaction failed step %zu (%s): %s",
                                step, act, rd.error().c_str());
            }
            int blk = h.fx.MapHash(rd->block_hash);
            int tx_idx = h.fx.MapTxIdx(blk, rd->tx->GetHash());
            c_entries.emplace(pit->second, blk, tx_idx);
        }
    }

    std::set<std::tuple<int, int, int>> m_entries;
    {
        size_t n = tlac_v_len(vs[g_v.spenderEntries]);
        for (size_t i = 0; i < n; ++i) {
            tlac_v rec = tlac_v_set_elem(vs[g_v.spenderEntries], i);
            m_entries.emplace(static_cast<int>(rec_int(rec, "h")),
                              static_cast<int>(rec_int(rec, "blk")),
                              static_cast<int>(rec_int(rec, "tx")));
        }
    }

    if (c_entries != m_entries) {
        return mismatch(abort_on_mismatch, "tsi spenderEntries mismatch step %zu (%s): core=%zu model=%zu",
                        step, act, c_entries.size(), m_entries.size());
    }

    for (int u = 0; u < NUM_OUTPOINTS; ++u) {
        auto res = h.idx->FindSpender(h.fx.outpoints[u]);
        if (!res.has_value()) {
            return mismatch(abort_on_mismatch, "tsi FindSpender(%d) error step %zu (%s): %s",
                            u, step, act, res.error().c_str());
        }
        int c_blk = -1;
        int c_tx = -1;
        if (res->has_value()) {
            c_blk = h.fx.MapHash(res->value().block_hash);
            c_tx = h.fx.MapTxIdx(c_blk, res->value().tx->GetHash());
        }
        tlac_v m_rec = fcn_get_int(vs[g_v.lookupSpender], u);
        int m_blk = static_cast<int>(rec_int(m_rec, "blk"));
        int m_tx = static_cast<int>(rec_int(m_rec, "tx"));
        if (c_blk != m_blk || c_tx != m_tx) {
            return mismatch(abort_on_mismatch, "tsi FindSpender(%d) mismatch step %zu (%s): core=(%d,%d) model=(%d,%d)",
                            u, step, act, c_blk, c_tx, m_blk, m_tx);
        }
    }

    return true;
}

int run_bfs_mode()
{
    return tlac_index_fx::run_index_bfs(get_core, cleanup_core, verify_refinement, "tsi");
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_index_fx::run_index_fuzz(data, size, MAX_STEPS, get_core, verify_refinement, "tsi");
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
