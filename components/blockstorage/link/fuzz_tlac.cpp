#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <functional>
#include <memory>

#define private public
#include <node/blockstorage.h>
#undef private

#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <logging.h>
#include <node/chainstate.h>
#include <node/kernel_notifications.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <sync.h>
#include <tinyformat.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <util/translation.h>
#include <validation.h>
#include "../../../tools/fuzz_core_node_env.h"

const TranslateFn G_TRANSLATION_FUN{nullptr};
const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"blockstorage_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr int N_MODEL{5};
constexpr int MAX_TAIL{294};
constexpr size_t MAX_STEPS{16};

struct OpDesc {
    std::string kind;
    int arg{0};
};

struct ObsState {
    uint32_t have_data{0};
    uint32_t have_undo{0};
    uint32_t is_pruned{0};
    std::array<int, N_MODEL> blk_file{};
    std::array<int, 2> file_blocks{};
    std::array<int, 2> h_first{};
    std::array<int, 2> h_last{};
    std::array<int, 2> blk_on_disk{};
    std::array<int, 2> rev_on_disk{};
    int cur_file{0};
    int tip_h{0};
    int have_pruned{0};
    int avail_0_to_4{0};
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int haveData{-1};
    int haveUndo{-1};
    int blkFile{-1};
    int fileBlocks{-1};
    int hFirst{-1};
    int hLast{-1};
    int blkOnDisk{-1};
    int revOnDisk{-1};
    int curFile{-1};
    int tipH{-1};
    int isPruned{-1};
    int availAll{-1};
    int havePruned{-1};
    int lastOp{-1};
};

tlac_core_env::NodeEnvOptions bs_node_opts()
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.prune_target = node::BlockManager::PRUNE_TARGET_MANUAL;
    opts.fast_prune = true;
    opts.prune = true;
    return opts;
}

struct CoreHarness {
    std::string tmpdir;
    fs::path root;
    fs::path template_dir;
    fs::path run_dir;
    std::vector<std::shared_ptr<const CBlock>> blks;
    tlac_core_env::CoreNodeEnv node;
    bool initialized{false};

    void EnsureInit()
    {
        if (initialized) return;
        initialized = true;
        LogInstance().DisableLogging();
        tmpdir = init_pid_tmp("bs_tlac");
        root = fs::PathFromString(tmpdir);
        template_dir = root / "template";
        run_dir = root / "run";

        ArgsManager local_args;
        auto params = CreateChainParams(local_args, ChainType::REGTEST);
        const auto& consensus = params->GetConsensus();
        const CScript spk = CScript() << OP_TRUE;
        blks.reserve(MAX_TAIL + 1);
        blks.push_back(std::make_shared<const CBlock>(params->GenesisBlock()));
        for (int h = 1; h <= MAX_TAIL; ++h) {
            bool pad_large = (h <= 5);
            blks.push_back(tlac_core_env::make_regtest_block(
                *blks.back(), h, {}, 0, 0, spk, consensus, pad_large ? 3 : 0, pad_large ? 8000 : 0, false));
        }

        tlac_core_env::CoreNodeEnv init_node;
        Assert(init_node.Start(template_dir, bs_node_opts()));
        std::vector<CBlockHeader> hdrs;
        for (int h = 1; h < N_MODEL; ++h) hdrs.push_back(static_cast<CBlockHeader>(*blks[h]));
        BlockValidationState state;
        Assert(init_node.ctx.chainman->ProcessNewBlockHeaders(hdrs, true, state));
        init_node.Stop(true);
    }

    ~CoreHarness()
    {
        node.Stop(false);
        cleanup_pid_tmp();
    }

    void Reset()
    {
        EnsureInit();
        node.Stop(false);
        tlac_core_env::copy_dir(template_dir, run_dir);
        Assert(node.Start(run_dir, bs_node_opts()));
    }

    void Apply(const OpDesc& op)
    {
        if (op.kind == "recv_blk") {
            Assert(op.arg >= 1 && op.arg < N_MODEL);
            node.ctx.chainman->ProcessNewBlock(blks[op.arg], true, true, nullptr);
        } else if (op.kind == "advance_tail") {
            int target_h = static_cast<int>(MIN_BLOCKS_TO_KEEP) + op.arg;
            Assert(target_h <= MAX_TAIL);
            for (int h = N_MODEL; h <= target_h; ++h) {
                node.ctx.chainman->ProcessNewBlock(blks[h], true, true, nullptr);
            }
        } else if (op.kind == "set_lock") {
            LOCK(::cs_main);
            node.ctx.chainman->m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{.height_first = op.arg});
        } else if (op.kind == "clear_lock") {
            LOCK(::cs_main);
            node.ctx.chainman->m_blockman.DeletePruneLock("idx");
        } else if (op.kind == "prune") {
            PruneBlockFilesManual(node.ctx.chainman->ActiveChainstate(), op.arg);
        } else if (op.kind == "reload") {
            node.Stop(true);
            Assert(node.Start(run_dir, bs_node_opts()));
        }
    }

    ObsState Observe() const
    {
        ObsState o;
        LOCK(::cs_main);
        auto& bm = node.ctx.chainman->m_blockman;
        std::array<const CBlockIndex*, N_MODEL> idxs{};
        for (int b = 0; b < N_MODEL; ++b) {
            const CBlockIndex* pi = bm.LookupBlockIndex(blks[b]->GetHash());
            idxs[b] = pi;
            Assert(pi != nullptr);
            bool hd = (pi->nStatus & BLOCK_HAVE_DATA) != 0;
            bool hu = (pi->nStatus & BLOCK_HAVE_UNDO) != 0;
            if (hd) o.have_data |= (1u << b);
            if (hu) o.have_undo |= (1u << b);
            if (bm.IsBlockPruned(*pi)) o.is_pruned |= (1u << b);
            o.blk_file[b] = pi->nTx > 0 ? pi->nFile : -1;
        }
        for (int f = 0; f < 2; ++f) {
            try {
                const kernel::CBlockFileInfo* fi = bm.GetBlockFileInfo(static_cast<size_t>(f));
                o.file_blocks[f] = static_cast<int>(fi->nBlocks);
                o.h_first[f] = static_cast<int>(fi->nHeightFirst);
                o.h_last[f] = static_cast<int>(fi->nHeightLast);
            } catch (const std::out_of_range&) {
                o.file_blocks[f] = 0;
                o.h_first[f] = 0;
                o.h_last[f] = 0;
            }
            o.blk_on_disk[f] = fs::exists(bm.GetBlockPosFilename(FlatFilePos(f, 0))) ? 1 : 0;
            fs::path rev_path = bm.m_undo_file_seq.FileName(FlatFilePos(f, 0));
            std::error_code ec;
            o.rev_on_disk[f] = (fs::exists(rev_path) && fs::file_size(rev_path, ec) > 0 && !ec) ? 1 : 0;
        }
        o.cur_file = std::min(bm.m_blockfile_cursors[node::BlockfileType::NORMAL]->file_num, 2);
        o.tip_h = node.ctx.chainman->ActiveHeight();
        o.have_pruned = bm.m_have_pruned ? 1 : 0;
        o.avail_0_to_4 = bm.CheckBlockDataAvailability(*idxs[N_MODEL - 1], *idxs[0], BLOCK_HAVE_DATA) ? 1 : 0;
        return o;
    }
};

CoreHarness* g_core = nullptr;
VarIdx g_v;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
}

CoreHarness& get_core()
{
    if (!g_core) g_core = new CoreHarness();
    return *g_core;
}

OpDesc ExtractOp(const tlac_v* vs)
{
    OpDesc op;
    tlac_v r = vs[g_v.lastOp];
    tlac_v f{};
    if (rec_try_get(r, "kind", &f)) op.kind = as_str(f);
    if (rec_try_get(r, "arg", &f)) op.arg = as_i32(f);
    return op;
}

ObsState ExtractModel(const tlac_v* vs)
{
    ObsState o;
    o.have_data = to_int_mask32(vs[g_v.haveData]);
    o.have_undo = to_int_mask32(vs[g_v.haveUndo]);
    o.is_pruned = to_int_mask32(vs[g_v.isPruned]);
    o.have_pruned = as_bool(vs[g_v.havePruned]) ? 1 : 0;
    for (int b = 0; b < N_MODEL; ++b) {
        tlac_v fv{};
        if (fcn_try_get_int(vs[g_v.blkFile], b, &fv)) o.blk_file[b] = as_i32(fv);
    }
    for (int f = 0; f < 2; ++f) {
        tlac_v v{};
        if (fcn_try_get_int(vs[g_v.fileBlocks], f, &v)) o.file_blocks[f] = as_i32(v);
        if (fcn_try_get_int(vs[g_v.hFirst], f, &v)) o.h_first[f] = as_i32(v);
        if (fcn_try_get_int(vs[g_v.hLast], f, &v)) o.h_last[f] = as_i32(v);
        if (fcn_try_get_int(vs[g_v.blkOnDisk], f, &v)) o.blk_on_disk[f] = as_bool(v) ? 1 : 0;
        if (fcn_try_get_int(vs[g_v.revOnDisk], f, &v)) o.rev_on_disk[f] = as_bool(v) ? 1 : 0;
    }
    o.cur_file = as_i32(vs[g_v.curFile]);
    o.tip_h = as_i32(vs[g_v.tipH]);
    o.avail_0_to_4 = as_bool(vs[g_v.availAll]) ? 1 : 0;
    return o;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    std::atexit(cleanup_all);
    init_model();
    g_v.haveData = var_index("haveData");
    g_v.haveUndo = var_index("haveUndo");
    g_v.blkFile = var_index("blkFile");
    g_v.fileBlocks = var_index("fileBlocks");
    g_v.hFirst = var_index("hFirst");
    g_v.hLast = var_index("hLast");
    g_v.blkOnDisk = var_index("blkOnDisk");
    g_v.revOnDisk = var_index("revOnDisk");
    g_v.curFile = var_index("curFile");
    g_v.tipH = var_index("tipH");
    g_v.isPruned = var_index("isPruned");
    g_v.availAll = var_index("availAll");
    g_v.havePruned = var_index("havePruned");
    g_v.lastOp = var_index("lastOp");
}

int run_bfs_mode()
{
    auto on_reset = [](size_t) -> bool {
        CoreHarness& h = get_core();
        h.Reset();
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState c_obs = h.Observe();
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            return mismatch(false, "blockstorage init mismatch: core=(hd=%u hu=%u tip=%d hp=%d f0=%d/%d..%d d=%d/%d) model=(hd=%u hu=%u tip=%d hp=%d f0=%d/%d..%d d=%d/%d)",
                            c_obs.have_data, c_obs.have_undo, c_obs.tip_h, c_obs.have_pruned,
                            c_obs.file_blocks[0], c_obs.h_first[0], c_obs.h_last[0], c_obs.blk_on_disk[0], c_obs.rev_on_disk[0],
                            m_obs.have_data, m_obs.have_undo, m_obs.tip_h, m_obs.have_pruned,
                            m_obs.file_blocks[0], m_obs.h_first[0], m_obs.h_last[0], m_obs.blk_on_disk[0], m_obs.rev_on_disk[0]);
        }
        return true;
    };
    auto on_step = [](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        OpDesc op = ExtractOp(vs.data());
        CoreHarness& h = get_core();
        h.Apply(op);
        ObsState c_obs = h.Observe();
        ObsState m_obs = ExtractModel(vs.data());
        if (!(c_obs == m_obs)) {
            return mismatch(false, "blockstorage mismatch step %zu (%s/%s %d): core=(hd=%u hu=%u tip=%d hp=%d f0=%d/%d..%d d=%d/%d) model=(hd=%u hu=%u tip=%d hp=%d f0=%d/%d..%d d=%d/%d)",
                            step_idx, act_name ? act_name : "", op.kind.c_str(), op.arg,
                            c_obs.have_data, c_obs.have_undo, c_obs.tip_h, c_obs.have_pruned,
                            c_obs.file_blocks[0], c_obs.h_first[0], c_obs.h_last[0], c_obs.blk_on_disk[0], c_obs.rev_on_disk[0],
                            m_obs.have_data, m_obs.have_undo, m_obs.tip_h, m_obs.have_pruned,
                            m_obs.file_blocks[0], m_obs.h_first[0], m_obs.h_last[0], m_obs.blk_on_disk[0], m_obs.rev_on_disk[0]);
        }
        return true;
    };
    return run_bfs(on_reset, on_step, cleanup_all);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    CoreHarness& h = get_core();
    auto on_reset = [&](size_t) {
        h.Reset();
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        if (!(h.Observe() == ExtractModel(vs.data()))) std::abort();
    };
    auto on_step = [&](const char*, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        OpDesc op = ExtractOp(vs.data());
        h.Apply(op);
        if (!(h.Observe() == ExtractModel(vs.data()))) {
            mismatch(true, "blockstorage fuzz mismatch step %zu (%s)", step_idx, op.kind.c_str());
        }
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
