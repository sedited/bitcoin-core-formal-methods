#include "../../../tools/fuzz_tlac_common.h"

#include <array>
#include <atomic>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <unordered_map>

#include <attributes.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <dbwrapper.h>
#include <flatfile.h>
#include <kernel/blockmanager_opts.h>
#include <kernel/caches.h>
#include <kernel/chainparams.h>
#include <kernel/cs_main.h>
#include <kernel/mempool_options.h>
#include <kernel/messagestartchars.h>
#include <logging.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/utxo_snapshot.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <txmempool.h>
#include <uint256.h>
#include <univalue.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/hasher.h>
#include <util/obfuscation.h>
#include <util/result.h>
#include <util/signalinterrupt.h>

#define private public
#define protected public
#include <node/blockstorage.h>
#undef private
#undef protected

#include <validation.h>
#include <node/chainstate.h>
#include <rpc/blockchain.h>
#include <test/util/setup_common.h>
#include "../../../tools/fuzz_core_node_env.h"


const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"assumeutxoprune_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;

struct Fixtures {
    fs::path root;
    fs::path template_dir;
    fs::path valid_snap;
    std::shared_ptr<const CBlock> blk109;
    std::shared_ptr<const CBlock> blk110;
    std::shared_ptr<const CBlock> blk111;
    std::vector<std::shared_ptr<const CBlock>> batch;
    std::shared_ptr<const CBlock> blk401b;
    std::shared_ptr<const CBlock> blk402b;
};

std::shared_ptr<const CBlock> MakeBlock(
    const CBlock& prev,
    int height,
    int tag,
    size_t target_add_size,
    const Consensus::Params& consensus)
{
    CBlock blk;
    blk.nVersion = 0x20000000;
    blk.hashPrevBlock = prev.GetHash();
    blk.nTime = prev.nTime + 1 + tag;
    blk.nBits = prev.nBits;
    blk.nNonce = 0;

    CMutableTransaction cb;
    cb.vin.resize(1);
    cb.vin[0].prevout.SetNull();
    cb.vin[0].scriptSig = CScript() << height << tag << OP_0;
    cb.vout.resize(1);
    cb.vout[0].nValue = GetBlockSubsidy(height, consensus);
    cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
    if (target_add_size > 0) {
        for (int i = 0; i < 8; ++i) {
            cb.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(8000, static_cast<unsigned char>(0x41 + i)));
        }
        blk.vtx.push_back(MakeTransactionRef(cb));
        size_t cur = GetSerializeSize(TX_WITH_WITNESS(blk)) + 8;
        if (target_add_size > cur + 20) {
            size_t pad = target_add_size - cur - 15;
            cb.vout.emplace_back(0, CScript() << OP_RETURN << std::vector<unsigned char>(pad, 0x5a));
        }
        blk.vtx[0] = MakeTransactionRef(std::move(cb));
    } else {
        blk.vtx.push_back(MakeTransactionRef(std::move(cb)));
    }
    blk.hashMerkleRoot = BlockMerkleRoot(blk);
    while (!CheckProofOfWork(blk.GetHash(), blk.nBits, consensus)) {
        ++blk.nNonce;
    }
    return std::make_shared<const CBlock>(blk);
}

void BuildFixtures(Fixtures& fx, const fs::path& base_tmp)
{
    fx.root = base_tmp / fs::PathFromString("aup_fuzz_" + std::to_string(getpid()));
    fs::create_directories(fx.root);
    fx.template_dir = fx.root / "template";
    fx.valid_snap = fx.root / "valid.dat";

    tlac_core_env::DiskTestChain100Setup setup{{"-nodebuglogfile"}};
    ChainstateManager& cm = *setup.m_node.chainman;
    setup.mineBlocks(8);
    {
        LOCK(::cs_main);
        cm.ActiveChainstate().ForceFlushStateToDisk();
    }
    tlac_core_env::copy_dir(cm.m_options.datadir, fx.template_dir);

    setup.mineBlocks(1);
    fx.blk109 = tlac_core_env::read_tip_block(cm);

    setup.mineBlocks(1);
    fx.blk110 = tlac_core_env::read_tip_block(cm);

    {
        FILE* outf = fsbridge::fopen(fx.valid_snap, "wb");
        if (!outf) std::abort();
        AutoFile auto_out{outf};
        CreateUTXOSnapshot(setup.m_node, cm.ActiveChainstate(), std::move(auto_out), fx.valid_snap, fx.valid_snap);
    }

    const auto& consensus = cm.GetParams().GetConsensus();
    fx.blk111 = MakeBlock(*fx.blk110, 111, 1, 65400, consensus);

    std::shared_ptr<const CBlock> prev = fx.blk111;
    std::shared_ptr<const CBlock> blk400;
    for (int h = 112; h <= 401; ++h) {
        auto b = MakeBlock(*prev, h, 0, 0, consensus);
        if (h == 400) blk400 = b;
        fx.batch.push_back(b);
        prev = b;
    }
    fx.blk401b = MakeBlock(*blk400, 401, 2, 0, consensus);
    fx.blk402b = MakeBlock(*fx.blk401b, 402, 2, 0, consensus);
}

tlac_core_env::NodeEnvOptions aup_node_opts(bool prune)
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.use_global_args = true;
    opts.create_blocks_dir = false;
    opts.use_xor = true;
    opts.prune_target = prune ? node::BlockManager::PRUNE_TARGET_MANUAL : 0;
    opts.fast_prune = true;
    opts.block_tree_cache_bytes = 512 * 1024;
    opts.coins_cache_bytes = 4_MiB;
    opts.prune = prune;
    opts.check_blocks = -1;
    opts.activate_best_chain = false;
    opts.flush_all_chainstates = true;
    return opts;
}

struct Observed {
    bool headers_ready{false};
    int num_cs{0};
    std::string snap_status;
    int ibd_tip{0};
    int snap_tip{0};
    int snap_h{-1};
    int norm_cur{-1};
    int assu_cur{-1};
    std::array<std::string, 4> fk;
    std::array<int, 4> ff{};
    std::array<int, 4> fl{};
    bool have_pruned{false};
    int lock_h{-1};
    bool pre_snap{false};
    bool undo_crash{false};
    int restarted{0};
    bool restart_load_ok{true};
    bool unpruned_load_ok{false};
};

struct Harness {
    Fixtures fx;
    tlac_core_env::DirGuard fx_guard;
    fs::path work_dir;
    tlac_core_env::CoreNodeEnv env;
    int restarted{0};
    bool last_restart_ok{true};
    bool last_unpruned_ok{false};

    Harness()
    {
        const char* tmp_env = std::getenv("TMPDIR");
        fs::path base_tmp = fs::PathFromString((tmp_env && *tmp_env) ? tmp_env : "/tmp");
        BuildFixtures(fx, base_tmp);
        fx_guard.dir = fx.root;
        fx_guard.owner = getpid();
        work_dir = fx.root / fs::PathFromString("work_" + std::to_string(getpid()));
    }

    ~Harness()
    {
        env.Stop(false);
    }

    void Reset()
    {
        env.Stop(false);
        work_dir = fx.root / fs::PathFromString("work_" + std::to_string(getpid()));
        tlac_core_env::copy_dir(fx.template_dir, work_dir);
        if (!env.Start(work_dir, aup_node_opts(true))) std::abort();
        restarted = 0;
        last_restart_ok = true;
        last_unpruned_ok = false;
    }

    bool DoActivate()
    {
        FILE* inf = fsbridge::fopen(fx.valid_snap, "rb");
        if (!inf) std::abort();
        AutoFile auto_in{inf};
        node::SnapshotMetadata meta{env.ctx.chainman->GetParams().MessageStart()};
        auto_in >> meta;
        auto res = env.ctx.chainman->ActivateSnapshot(auto_in, meta, false);
        return res.has_value();
    }

    bool ApplyAction(const char* act)
    {
        last_restart_ok = true;
        last_unpruned_ok = false;
        if (std::strcmp(act, "SyncHeaders") == 0) {
            BlockValidationState state;
            std::vector<CBlockHeader> hdrs{*fx.blk109, *fx.blk110};
            if (!env.ctx.chainman->ProcessNewBlockHeaders(hdrs, true, state)) std::abort();
            return true;
        }
        if (std::strcmp(act, "ReceivePreSnap110") == 0) {
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk110, true, true, nullptr)) std::abort();
            return true;
        }
        if (std::strcmp(act, "ActivateSnapshot") == 0) {
            DoActivate();
            return true;
        }
        if (std::strcmp(act, "AdvanceIBD109") == 0) {
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk109, true, true, nullptr)) std::abort();
            return true;
        }
        if (std::strcmp(act, "AdvanceIBD110") == 0) {
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk110, true, true, nullptr)) std::abort();
            return true;
        }
        if (std::strcmp(act, "ReceiveSnapBlk111") == 0) {
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk111, true, true, nullptr)) std::abort();
            return true;
        }
        if (std::strcmp(act, "ReceiveSnapBatch") == 0) {
            for (const auto& b : fx.batch) {
                if (!env.ctx.chainman->ProcessNewBlock(b, true, true, nullptr)) std::abort();
            }
            return true;
        }
        if (std::strcmp(act, "ReorgSnap") == 0) {
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk401b, true, true, nullptr)) std::abort();
            if (!env.ctx.chainman->ProcessNewBlock(fx.blk402b, true, true, nullptr)) std::abort();
            return true;
        }
        if (std::strcmp(act, "SetLock0") == 0) {
            LOCK(::cs_main);
            env.ctx.chainman->m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{0});
            return true;
        }
        if (std::strcmp(act, "SetLock121") == 0) {
            LOCK(::cs_main);
            env.ctx.chainman->m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{121});
            return true;
        }
        if (std::strcmp(act, "SetLock122") == 0) {
            LOCK(::cs_main);
            env.ctx.chainman->m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{122});
            return true;
        }
        if (std::strcmp(act, "SetLock401") == 0) {
            LOCK(::cs_main);
            env.ctx.chainman->m_blockman.UpdatePruneLock("idx", node::PruneLockInfo{401});
            return true;
        }
        if (std::strcmp(act, "DelLock") == 0) {
            LOCK(::cs_main);
            env.ctx.chainman->m_blockman.DeletePruneLock("idx");
            return true;
        }
        if (std::strcmp(act, "ManualPrune") == 0) {
            PruneBlockFilesManual(env.ctx.chainman->ActiveChainstate(), 113);
            return true;
        }
        if (std::strcmp(act, "Restart") == 0) {
            env.Stop(true);
            last_restart_ok = env.Start(work_dir, aup_node_opts(true));
            ++restarted;
            return true;
        }
        if (std::strcmp(act, "RestartUnpruned") == 0 || std::strcmp(act, "RestartUnprunedOk") == 0) {
            env.Stop(true);
            last_unpruned_ok = env.Start(work_dir, aup_node_opts(false));
            if (!last_unpruned_ok) {
                if (!env.Start(work_dir, aup_node_opts(true))) std::abort();
            }
            return true;
        }
        return false;
    }

    Observed Observe()
    {
        Observed o;
        ChainstateManager& cm = *env.ctx.chainman;
        LOCK(::cs_main);
        auto& bm = cm.m_blockman;
        const CBlockIndex* idx110 = bm.LookupBlockIndex(fx.blk110->GetHash());
        o.headers_ready = (idx110 != nullptr);
        o.num_cs = static_cast<int>(cm.m_chainstates.size());
        o.snap_status = "NONE";
        o.ibd_tip = cm.m_chainstates[0]->m_chain.Height();
        o.snap_tip = 0;
        if (o.num_cs == 2) {
            Chainstate& cs1 = *cm.m_chainstates[1];
            if (cs1.m_assumeutxo == Assumeutxo::UNVALIDATED) o.snap_status = "UNVALIDATED";
            else if (cs1.m_assumeutxo == Assumeutxo::VALIDATED) o.snap_status = "VALIDATED";
            o.snap_tip = cs1.m_chain.Height();
        }
        o.snap_h = bm.m_snapshot_height.value_or(-1);
        o.norm_cur = bm.m_blockfile_cursors[node::BlockfileType::NORMAL]
            ? bm.m_blockfile_cursors[node::BlockfileType::NORMAL]->file_num : -1;
        o.assu_cur = bm.m_blockfile_cursors[node::BlockfileType::ASSUMED]
            ? bm.m_blockfile_cursors[node::BlockfileType::ASSUMED]->file_num : -1;
        o.fk = {"NONE", "NONE", "NONE", "NONE"};
        for (int f = 0; f < 4; ++f) {
            if (static_cast<size_t>(f) < bm.m_blockfile_info.size()) {
                const auto& info = bm.m_blockfile_info[f];
                if (info.nSize == 0) o.fk[f] = "PRUNED";
                else if (info.nSize >= 62000) o.fk[f] = "FULL";
                else o.fk[f] = "SMALL";
                o.ff[f] = static_cast<int>(info.nHeightFirst);
                o.fl[f] = static_cast<int>(info.nHeightLast);
            }
        }
        o.have_pruned = bm.m_have_pruned;
        o.lock_h = -1;
        auto lit = bm.m_prune_locks.find("idx");
        if (lit != bm.m_prune_locks.end()) {
            o.lock_h = lit->second.height_first;
        }
        o.pre_snap = (idx110 != nullptr && (idx110->nStatus & BLOCK_HAVE_DATA) && o.ibd_tip < 110);
        o.undo_crash = false;
        o.restarted = restarted;
        o.restart_load_ok = last_restart_ok;
        o.unpruned_load_ok = last_unpruned_ok;
        return o;
    }
};

struct VarIdx {
    int headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight;
    int normalCursor, assumedCursor, fileKind, fileFirst, fileLast;
    int havePruned, lockH, preSnapOnDisk, undoCrash, restarted;
};

Harness* g_core = nullptr;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void on_exit_cleanup()
{
    if (!tlac_common::is_bfs_mode() && tlac_common::env_flag("TLAC_STATS", false) && g_total_runs > 0) {
        uint64_t max_d = 0, cum = 0, med = 0;
        uint64_t half = (g_total_runs + 1) / 2;
        for (size_t i = 0; i < g_depth_hist.size(); ++i) {
            if (g_depth_hist[i] > 0) max_d = i;
            if (cum < half && cum + g_depth_hist[i] >= half) med = i;
            cum += g_depth_hist[i];
        }
        std::fprintf(stderr, "TLAC_STATS runs=%llu median_depth=%llu max_depth=%llu\n",
                     (unsigned long long)g_total_runs, (unsigned long long)med, (unsigned long long)max_d);
        tlac_fuzz_stats_report(stderr);
    }
    delete g_core;
    g_core = nullptr;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    g_core = new Harness();

    tlac_common::init_model();
    g_v.headersReady = tlac_common::var_index("headersReady");
    g_v.numCS = tlac_common::var_index("numCS");
    g_v.snapStatus = tlac_common::var_index("snapStatus");
    g_v.ibdTip = tlac_common::var_index("ibdTip");
    g_v.snapTip = tlac_common::var_index("snapTip");
    g_v.snapHeight = tlac_common::var_index("snapHeight");
    g_v.normalCursor = tlac_common::var_index("normalCursor");
    g_v.assumedCursor = tlac_common::var_index("assumedCursor");
    g_v.fileKind = tlac_common::var_index("fileKind");
    g_v.fileFirst = tlac_common::var_index("fileFirst");
    g_v.fileLast = tlac_common::var_index("fileLast");
    g_v.havePruned = tlac_common::var_index("havePruned");
    g_v.lockH = tlac_common::var_index("lockH");
    g_v.preSnapOnDisk = tlac_common::var_index("preSnapOnDisk");
    g_v.undoCrash = tlac_common::var_index("undoCrash");
    g_v.restarted = tlac_common::var_index("restarted");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    using namespace tlac_common;
    if (std::strcmp(act, "Restart") == 0 && !c.restart_load_ok) {
        return mismatch(abort_on_mismatch, "assumeutxoprune step %zu (Restart): load failed", step);
    }
    if (std::strcmp(act, "RestartUnpruned") == 0 || std::strcmp(act, "RestartUnprunedOk") == 0) {
        bool exp_ok = std::strcmp(act, "RestartUnprunedOk") == 0;
        if (c.unpruned_load_ok != exp_ok) {
            return mismatch(abort_on_mismatch, "assumeutxoprune step %zu (RestartUnpruned): load_ok mismatch model=%d core=%d",
                            step, (int)exp_ok, (int)c.unpruned_load_ok);
        }
    }

    std::array<tlac_v, 32> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    bool m_hdr = as_bool(vs[g_v.headersReady]);
    int m_ncs = as_i32(vs[g_v.numCS]);
    std::string m_sst = as_str(vs[g_v.snapStatus]);
    int m_ibd = as_i32(vs[g_v.ibdTip]);
    int m_stp = as_i32(vs[g_v.snapTip]);
    int m_sh = as_i32(vs[g_v.snapHeight]);
    int m_nc = as_i32(vs[g_v.normalCursor]);
    int m_ac = as_i32(vs[g_v.assumedCursor]);
    bool m_hp = as_bool(vs[g_v.havePruned]);
    int m_lh = as_i32(vs[g_v.lockH]);
    bool m_ps = as_bool(vs[g_v.preSnapOnDisk]);
    bool m_uc = as_bool(vs[g_v.undoCrash]);
    int m_rst = as_i32(vs[g_v.restarted]);

    for (int f = 0; f < 4; ++f) {
        std::string mfk = fcn_str_at(vs[g_v.fileKind], f);
        int mff = static_cast<int>(fcn_int_at(vs[g_v.fileFirst], f));
        int mfl = static_cast<int>(fcn_int_at(vs[g_v.fileLast], f));
        if (mfk != c.fk[f] || mff != c.ff[f] || mfl != c.fl[f]) {
            return mismatch(abort_on_mismatch, "assumeutxoprune step %zu (%s): file[%d] mismatch model=(%s %d..%d) core=(%s %d..%d)",
                            step, act, f, mfk.c_str(), mff, mfl, c.fk[f].c_str(), c.ff[f], c.fl[f]);
        }
    }

    if (m_hdr != c.headers_ready || m_ncs != c.num_cs || m_sst != c.snap_status ||
        m_ibd != c.ibd_tip || m_stp != c.snap_tip || m_sh != c.snap_h ||
        m_nc != c.norm_cur || m_ac != c.assu_cur || m_hp != c.have_pruned ||
        m_lh != c.lock_h || m_ps != c.pre_snap || m_uc != c.undo_crash ||
        m_rst != c.restarted) {
        return mismatch(
            abort_on_mismatch,
            "assumeutxoprune step %zu (%s): state mismatch "
            "model=(hdr=%d ncs=%d st=%s ibd=%d stp=%d sh=%d cur=%d/%d hp=%d lh=%d ps=%d uc=%d rst=%d) "
            "core=(hdr=%d ncs=%d st=%s ibd=%d stp=%d sh=%d cur=%d/%d hp=%d lh=%d ps=%d uc=%d rst=%d)",
            step, act,
            (int)m_hdr, m_ncs, m_sst.c_str(), m_ibd, m_stp, m_sh, m_nc, m_ac,
            (int)m_hp, m_lh, (int)m_ps, (int)m_uc, m_rst,
            (int)c.headers_ready, c.num_cs, c.snap_status.c_str(), c.ibd_tip, c.snap_tip, c.snap_h,
            c.norm_cur, c.assu_cur, (int)c.have_pruned, c.lock_h, (int)c.pre_snap, (int)c.undo_crash, c.restarted);
    }
    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    g_core->Reset();
    return c->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    if (!g_core->ApplyAction(act)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        return TLAC_BFS_CB_STOP;
    }
    return c->record_check(check_refinement(g_core->Observe(), step_idx, act, false));
}

int run_bfs_mode()
{
    tlac_common::BfsStats ctx{};
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->Reset();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) {
                std::fprintf(stderr, "unknown action: %s\n", act);
                std::abort();
            }
            check_refinement(g_core->Observe(), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
