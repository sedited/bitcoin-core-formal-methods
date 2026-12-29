#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <functional>
#include <memory>

#include <blockfilter.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <flatfile.h>
#include <index/db_key.h>
#include <interfaces/chain.h>
#include <node/context.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <sync.h>
#include <uint256.h>
#include <undo.h>
#include <util/check.h>
#include <util/fs.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <node/blockstorage.h>
#include <validation.h>
#include <index/base.h>
#include <index/blockfilterindex.h>
#undef protected
#undef private

#include <test/util/setup_common.h>
#include "../../../tools/fuzz_index_fixtures.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"blockfilterindex_fuzz_tlac"};
};

#ifndef BFI_N
#define BFI_N 5
#endif

namespace {

using namespace tlac_common;

constexpr int CFG_N = BFI_N;
constexpr int CFG_MAX_H = 3;
constexpr size_t MAX_STEPS = 24;
constexpr uint8_t DB_FILTER_POS_KEY{'P'};

struct LocalDBVal {
    uint256 hash;
    uint256 header;
    FlatFilePos pos;

    SERIALIZE_METHODS(LocalDBVal, obj) { READWRITE(obj.hash, obj.header, obj.pos); }
};

struct BlockFixtures : tlac_index_fx::IndexBlockSet<CFG_N> {
    std::array<uint256, CFG_N> filter_hashes;
    std::array<uint256, CFG_N> filter_headers;
    uint64_t rec_size{0};
    bool ready{false};

    void EnsureBuilt(const CChainParams& params)
    {
        if (ready) return;
        blocks[0] = std::make_shared<const CBlock>(params.GenesisBlock());
        for (int i = 1; i < CFG_N; ++i) {
            const auto& sp = tlac_index_fx::TREE_5[i];
            blocks[i] = tlac_core_env::make_fork_block(*blocks[sp.parent], sp.height, sp.tag, params.GetConsensus());
        }
        PopulateHashMap();
        for (int i = 0; i < CFG_N; ++i) {
            BlockFilter f(BlockFilterType::BASIC, *blocks[i], CBlockUndo{});
            filter_hashes[i] = f.GetHash();
            uint256 prev_hdr = (i == 0) ? uint256{} : filter_headers[tlac_index_fx::TREE_5[i].parent];
            filter_headers[i] = f.ComputeHeader(prev_hdr);
            uint64_t sz = GetSerializeSize(f.GetBlockHash()) + GetSerializeSize(f.GetEncodedFilter());
            if (i == 0) rec_size = sz;
            else if (sz != rec_size) std::abort();
        }
        ready = true;
    }

    int MapHeader(const uint256& hdr) const
    {
        if (hdr.IsNull()) return -1;
        for (int i = 0; i < CFG_N; ++i) {
            if (filter_headers[i] == hdr) return i;
        }
        return -2;
    }
};

struct VarIdx {
    int chainBlocks = -1;
    int chainTip = -1;
    int flushedTip = -1;
    int initialized = -1;
    int initFailed = -1;
    int synced = -1;
    int bestBlock = -1;
    int dbBestBlock = -1;
    int pruneLock = -1;
    int heightIdx = -1;
    int hashIdx = -1;
    int nextPos = -1;
    int dbPos = -1;
    int lastHeader = -1;
    int headersCache = -1;
    int lookupFilter = -1;
    int lookupHeader = -1;
    int lookupRange0 = -1;
    int lookupRange1 = -1;
    int restarts = -1;
};

struct CoreHarness {
    std::unique_ptr<TestingSetup> setup;
    std::unique_ptr<BlockFilterIndex> idx;
    BlockFixtures fx;
    bool init_failed{false};
    int restarts{0};
    std::array<bool, CFG_N> submitted{};

    CoreHarness()
    {
        init_pid_tmp("bfi_tlac");
    }

    ~CoreHarness()
    {
        Teardown();
        cleanup_pid_tmp();
    }

    void Teardown()
    {
        tlac_index_fx::stop_index(idx);
        setup.reset();
    }

    void Reset()
    {
        Teardown();
        setup = tlac_index_fx::make_index_testing_setup();
        setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        fx.EnsureBuilt(setup->m_node.chainman->GetParams());
        idx = std::make_unique<BlockFilterIndex>(
            interfaces::MakeChain(setup->m_node),
            BlockFilterType::BASIC,
            1 << 16,
            false,
            true);
        init_failed = false;
        restarts = 0;
        submitted.fill(false);
        submitted[0] = true;
    }

    bool Step(const char* act)
    {
        if (std::strcmp(act, "InitIndex") == 0) {
            bool ok = idx->Init();
            init_failed = !ok;
            return true;
        }
        if (std::strcmp(act, "SyncIndex") == 0) {
            idx->Sync();
            return true;
        }
        if (std::strncmp(act, "ConnectBlock_", 13) == 0) {
            int b = std::atoi(act + 13);
            if (b < 1 || b >= CFG_N) return false;
            tlac_index_fx::connect_block_and_sync(setup->m_node, fx.blocks[b]);
            submitted[b] = true;
            return true;
        }
        if (std::strcmp(act, "FlushChainState") == 0) {
            tlac_index_fx::flush_chainstate_and_sync(setup->m_node);
            return true;
        }
        if (std::strcmp(act, "LookupHeaderCheckpoint") == 0) {
            const CBlockIndex* gen = nullptr;
            {
                LOCK(::cs_main);
                gen = setup->m_node.chainman->ActiveChain().Genesis();
            }
            uint256 hdr_out;
            bool ok = idx->LookupFilterHeader(gen, hdr_out);
            return ok && hdr_out == fx.filter_headers[0];
        }
        if (std::strcmp(act, "RestartIndex") == 0) {
            tlac_index_fx::stop_index(idx);
            idx = std::make_unique<BlockFilterIndex>(
                interfaces::MakeChain(setup->m_node),
                BlockFilterType::BASIC,
                1 << 16,
                false,
                false);
            bool ok = idx->Init();
            init_failed = !ok;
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
    g_v.initFailed = var_index("initFailed");
    g_v.synced = var_index("synced");
    g_v.bestBlock = var_index("bestBlock");
    g_v.dbBestBlock = var_index("dbBestBlock");
    g_v.pruneLock = var_index("pruneLock");
    g_v.heightIdx = var_index("heightIdx");
    g_v.hashIdx = var_index("hashIdx");
    g_v.nextPos = var_index("nextPos");
    g_v.dbPos = var_index("dbPos");
    g_v.lastHeader = var_index("lastHeader");
    g_v.headersCache = var_index("headersCache");
    g_v.lookupFilter = var_index("lookupFilter");
    g_v.lookupHeader = var_index("lookupHeader");
    g_v.lookupRange0 = var_index("lookupRange0");
    g_v.lookupRange1 = var_index("lookupRange1");
    g_v.restarts = var_index("restarts");
}

bool check_refinement(CoreHarness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    ChainstateManager& cm = *Assert(h.setup->m_node.chainman);
    const std::string idx_name = h.idx->GetName();
    auto snap = tlac_index_fx::observe_chain<CFG_N>(cm, h.fx, &idx_name);
    int c_chain_tip = snap.chain_tip;
    int c_flushed_tip = snap.flushed_tip;
    int c_prune_lock = snap.prune_lock;
    auto& pindices = snap.pindices;
    uint32_t c_chain_blocks = snap.chain_blocks;

    bool c_init = h.idx->m_init.load();
    bool c_init_fail = h.init_failed;
    bool c_synced = h.idx->m_synced.load();
    bool c_until_synced = h.idx->BlockUntilSyncedToCurrentChain();
    int c_best = h.fx.MapIndex(h.idx->m_best_block_index.load());
    int c_db_best = tlac_index_fx::read_db_best(h.idx.get(), h.fx);

    std::array<int, CFG_MAX_H + 1> c_hidx{};
    for (int ht = 0; ht <= CFG_MAX_H; ++ht) {
        std::pair<uint256, LocalDBVal> val;
        if (h.idx->m_db->Read(index_util::DBHeightKey(ht), val)) {
            c_hidx[ht] = h.fx.MapHash(val.first);
        } else {
            c_hidx[ht] = -1;
        }
    }

    uint32_t c_hash_idx = 0;
    for (int b = 0; b < CFG_N; ++b) {
        if (h.idx->m_db->Exists(index_util::DBHashKey(h.fx.hashes[b]))) {
            c_hash_idx |= (1u << static_cast<unsigned>(b));
        }
    }

    int c_next_pos = static_cast<int>(h.idx->m_next_filter_pos.nPos / h.fx.rec_size);
    FlatFilePos db_fpos(0, 0);
    if (!h.idx->m_db->Read(DB_FILTER_POS_KEY, db_fpos)) {
        db_fpos = FlatFilePos(0, 0);
    }
    int c_db_pos = static_cast<int>(db_fpos.nPos / h.fx.rec_size);
    int c_last_hdr = h.fx.MapHeader(h.idx->m_last_header);

    uint32_t c_hdr_cache = 0;
    bool c_hdr_cache_val_ok = true;
    {
        LOCK(h.idx->m_cs_headers_cache);
        for (int b = 0; b < CFG_N; ++b) {
            auto it = h.idx->m_headers_cache.find(h.fx.hashes[b]);
            if (it != h.idx->m_headers_cache.end()) {
                c_hdr_cache |= (1u << static_cast<unsigned>(b));
                if (it->second != h.fx.filter_headers[b]) {
                    c_hdr_cache_val_ok = false;
                }
            }
        }
    }
    if (!c_hdr_cache_val_ok) {
        return mismatch(abort_on_mismatch, "bfi headersCache value mismatch step %zu (%s)", step, act);
    }

    uint32_t m_chain_blocks = to_int_mask32(vs[g_v.chainBlocks]);
    int m_chain_tip = as_i32(vs[g_v.chainTip]);
    int m_flushed_tip = as_i32(vs[g_v.flushedTip]);
    bool m_init = as_bool(vs[g_v.initialized]);
    bool m_init_fail = as_bool(vs[g_v.initFailed]);
    bool m_synced = as_bool(vs[g_v.synced]);
    int m_best = as_i32(vs[g_v.bestBlock]);
    int m_db_best = as_i32(vs[g_v.dbBestBlock]);
    int m_prune_lock = as_i32(vs[g_v.pruneLock]);
    uint32_t m_hash_idx = to_int_mask32(vs[g_v.hashIdx]);
    int m_next_pos = as_i32(vs[g_v.nextPos]);
    int m_db_pos = as_i32(vs[g_v.dbPos]);
    int m_last_hdr = as_i32(vs[g_v.lastHeader]);
    uint32_t m_hdr_cache = to_int_mask32(vs[g_v.headersCache]);
    int m_restarts = as_i32(vs[g_v.restarts]);

    bool has_mismatch = (c_chain_blocks != m_chain_blocks || c_chain_tip != m_chain_tip ||
                         c_flushed_tip != m_flushed_tip || c_init != m_init ||
                         c_init_fail != m_init_fail || c_synced != m_synced ||
                         c_until_synced != m_synced ||
                         c_best != m_best || c_db_best != m_db_best ||
                         c_prune_lock != m_prune_lock || c_hash_idx != m_hash_idx ||
                         c_next_pos != m_next_pos || c_db_pos != m_db_pos ||
                         c_last_hdr != m_last_hdr || c_hdr_cache != m_hdr_cache ||
                         h.restarts != m_restarts);

    if (!has_mismatch) {
        for (int ht = 0; ht <= CFG_MAX_H; ++ht) {
            int m_h = static_cast<int>(fcn_int_at(vs[g_v.heightIdx], ht));
            if (c_hidx[ht] != m_h) {
                return mismatch(abort_on_mismatch, "bfi heightIdx[%d] mismatch step %zu (%s): core=%d model=%d",
                                ht, step, act, c_hidx[ht], m_h);
            }
        }
    }

    if (has_mismatch) {
        return mismatch(abort_on_mismatch,
                        "bfi mismatch step %zu (%s): core=(cb=%u tip=%d fl=%d in=%d fail=%d sy=%d bb=%d db=%d pl=%d hx=%u np=%d dp=%d lh=%d hc=%u rs=%d) "
                        "model=(cb=%u tip=%d fl=%d in=%d fail=%d sy=%d bb=%d db=%d pl=%d hx=%u np=%d dp=%d lh=%d hc=%u rs=%d)",
                        step, act,
                        c_chain_blocks, c_chain_tip, c_flushed_tip, (int)c_init, (int)c_init_fail, (int)c_synced,
                        c_best, c_db_best, c_prune_lock, c_hash_idx, c_next_pos, c_db_pos, c_last_hdr, c_hdr_cache, h.restarts,
                        m_chain_blocks, m_chain_tip, m_flushed_tip, (int)m_init, (int)m_init_fail, (int)m_synced,
                        m_best, m_db_best, m_prune_lock, m_hash_idx, m_next_pos, m_db_pos, m_last_hdr, m_hdr_cache, m_restarts);
    }

    for (int b = 0; b < CFG_N; ++b) {
        if (!pindices[b]) continue;
        bool m_lf = fcn_bool_at(vs[g_v.lookupFilter], b);
        BlockFilter flt;
        bool c_lf = h.idx->LookupFilter(pindices[b], flt);
        if (c_lf != m_lf || (c_lf && flt.GetHash() != h.fx.filter_hashes[b])) {
            return mismatch(abort_on_mismatch, "bfi LookupFilter(%d) mismatch step %zu (%s): core=%d model=%d",
                            b, step, act, (int)c_lf, (int)m_lf);
        }
        {
            bool m_lh = fcn_bool_at(vs[g_v.lookupHeader], b);
            bool was_cached = (c_hdr_cache & (1u << static_cast<unsigned>(b))) != 0;
            uint256 hdr_out;
            bool c_lh = h.idx->LookupFilterHeader(pindices[b], hdr_out);
            bool cache_entry_ok = true;
            if (tlac_index_fx::TREE_5[b].height == 0 && !was_cached) {
                LOCK(h.idx->m_cs_headers_cache);
                auto it = h.idx->m_headers_cache.find(h.fx.hashes[b]);
                if (c_lh && (it == h.idx->m_headers_cache.end() || it->second != h.fx.filter_headers[b])) {
                    cache_entry_ok = false;
                }
                h.idx->m_headers_cache.erase(h.fx.hashes[b]);
            }
            if (c_lh != m_lh || (c_lh && hdr_out != h.fx.filter_headers[b]) || !cache_entry_ok) {
                return mismatch(abort_on_mismatch, "bfi LookupFilterHeader(%d) mismatch step %zu (%s): core=%d model=%d cache_ok=%d",
                                b, step, act, (int)c_lh, (int)m_lh, (int)cache_entry_ok);
            }
        }
        for (int start = 0; start <= 1; ++start) {
            bool m_lr = fcn_bool_at(vs[start == 0 ? g_v.lookupRange0 : g_v.lookupRange1], b);
            std::vector<BlockFilter> range_flts;
            std::vector<uint256> range_hashes;
            bool c_lr = h.idx->LookupFilterRange(start, pindices[b], range_flts);
            bool c_lhr = h.idx->LookupFilterHashRange(start, pindices[b], range_hashes);
            bool contents_ok = true;
            if (c_lr && static_cast<int>(range_flts.size()) != tlac_index_fx::TREE_5[b].height - start + 1) contents_ok = false;
            if (c_lhr && static_cast<int>(range_hashes.size()) != tlac_index_fx::TREE_5[b].height - start + 1) contents_ok = false;
            if (contents_ok) {
                for (int a = b; tlac_index_fx::TREE_5[a].height >= start; a = tlac_index_fx::TREE_5[a].parent) {
                    size_t i = static_cast<size_t>(tlac_index_fx::TREE_5[a].height - start);
                    if (c_lr && (range_flts[i].GetHash() != h.fx.filter_hashes[a] || range_flts[i].GetBlockHash() != h.fx.hashes[a])) contents_ok = false;
                    if (c_lhr && range_hashes[i] != h.fx.filter_hashes[a]) contents_ok = false;
                    if (a == 0) break;
                }
            }
            if (c_lr != m_lr || c_lhr != m_lr || !contents_ok) {
                return mismatch(abort_on_mismatch, "bfi LookupRange(%d, %d) mismatch step %zu (%s): lr=%d lhr=%d model=%d contents=%d",
                                start, b, step, act, (int)c_lr, (int)c_lhr, (int)m_lr, (int)contents_ok);
            }
        }
    }

    return true;
}

int run_bfs_mode()
{
    return tlac_index_fx::run_index_bfs(get_core, cleanup_core, check_refinement, "bfi");
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return tlac_index_fx::run_index_fuzz(data, size, MAX_STEPS, get_core, check_refinement, "bfi");
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
