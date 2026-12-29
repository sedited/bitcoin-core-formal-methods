#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <functional>
#include <memory>
#include <optional>

#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/caches.h>
#include <kernel/mempool_options.h>
#include <logging.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/context.h>
#include <node/kernel_notifications.h>
#include <node/utxo_snapshot.h>
#include <node/warnings.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <rpc/blockchain.h>
#include <script/script.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <uint256.h>
#include <univalue.h>
#include <util/byte_units.h>
#include <util/check.h>
#include <util/fs.h>
#include <util/signalinterrupt.h>
#include <validation.h>
#include "../../../tools/fuzz_core_node_env.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"assumeutxo_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr size_t MAX_STEPS{16};

struct Fixtures {
    fs::path root;
    fs::path template_dir;
    fs::path valid_snap;
    fs::path bad_base_snap;
    fs::path bad_hash_snap;
    std::shared_ptr<const CBlock> blk109;
    std::shared_ptr<const CBlock> blk110;
    std::shared_ptr<const CBlock> blk111a;
    std::shared_ptr<const CBlock> blk112a;
    std::shared_ptr<const CBlock> blk111b;
    std::shared_ptr<const CBlock> blk112b;
    std::shared_ptr<const CBlock> blk113b;
    std::map<uint256, int> tip_map;
};

void BuildFixtures(Fixtures& fx, const fs::path& base_tmp)
{
    fx.root = base_tmp / fs::PathFromString("au_fx_" + std::to_string(::getpid()));
    fs::create_directories(fx.root);
    fx.template_dir = fx.root / "template";
    fx.valid_snap = fx.root / "valid.dat";
    fx.bad_base_snap = fx.root / "bad_base.dat";
    fx.bad_hash_snap = fx.root / "bad_hash.dat";

    tlac_core_env::DiskTestChain100Setup setup;
    ChainstateManager& cm = *Assert(setup.m_node.chainman);
    setup.mineBlocks(8);
    {
        LOCK(::cs_main);
        cm.ActiveChainstate().ForceFlushStateToDisk();
        fx.tip_map[cm.ActiveTip()->GetBlockHash()] = 0;
    }
    tlac_core_env::copy_dir(cm.m_options.datadir, fx.template_dir);

    setup.mineBlocks(1);
    fx.blk109 = tlac_core_env::read_tip_block(cm);
    fx.tip_map[fx.blk109->GetHash()] = 1;

    setup.mineBlocks(1);
    fx.blk110 = tlac_core_env::read_tip_block(cm);
    fx.tip_map[fx.blk110->GetHash()] = 2;

    {
        FILE* outf = fsbridge::fopen(fx.valid_snap, "wb");
        Assert(outf != nullptr);
        AutoFile auto_out{outf};
        CreateUTXOSnapshot(setup.m_node, cm.ActiveChainstate(), std::move(auto_out), fx.valid_snap, fx.valid_snap);
    }

    {
        FILE* inf = fsbridge::fopen(fx.valid_snap, "rb");
        AutoFile auto_in{inf};
        node::SnapshotMetadata meta{cm.GetParams().MessageStart()};
        auto_in >> meta;
        std::vector<std::byte> rest;
        try {
            while (true) {
                std::byte b;
                auto_in >> b;
                rest.push_back(b);
            }
        } catch (const std::ios_base::failure&) {
        }

        node::SnapshotMetadata bad_base_meta{cm.GetParams().MessageStart()};
        bad_base_meta.m_base_blockhash = uint256::ONE;
        bad_base_meta.m_coins_count = meta.m_coins_count;
        FILE* outf = fsbridge::fopen(fx.bad_base_snap, "wb");
        AutoFile auto_out{outf};
        auto_out << bad_base_meta;
        auto_out.write(rest);
    }

    {
        FILE* inf = fsbridge::fopen(fx.valid_snap, "rb");
        AutoFile auto_in{inf};
        node::SnapshotMetadata meta{cm.GetParams().MessageStart()};
        auto_in >> meta;
        Txid txid;
        auto_in >> txid;
        (void)ReadCompactSize(auto_in);
        (void)ReadCompactSize(auto_in);
        Coin coin;
        auto_in >> coin;

        std::vector<std::byte> rest;
        try {
            while (true) {
                std::byte b;
                auto_in >> b;
                rest.push_back(b);
            }
        } catch (const std::ios_base::failure&) {
        }

        node::SnapshotMetadata bad_hash_meta{cm.GetParams().MessageStart()};
        bad_hash_meta.m_base_blockhash = meta.m_base_blockhash;
        bad_hash_meta.m_coins_count = meta.m_coins_count - 1;
        FILE* outf = fsbridge::fopen(fx.bad_hash_snap, "wb");
        AutoFile auto_out{outf};
        auto_out << bad_hash_meta;
        auto_out.write(rest);
    }

    setup.mineBlocks(1);
    fx.blk111a = tlac_core_env::read_tip_block(cm);
    fx.tip_map[fx.blk111a->GetHash()] = 3;

    setup.mineBlocks(1);
    fx.blk112a = tlac_core_env::read_tip_block(cm);
    fx.tip_map[fx.blk112a->GetHash()] = 4;

    const auto& consensus = cm.GetParams().GetConsensus();
    fx.blk111b = tlac_core_env::make_fork_block(*fx.blk110, 111, 71, consensus);
    fx.blk112b = tlac_core_env::make_fork_block(*fx.blk111b, 112, 72, consensus);
    fx.blk113b = tlac_core_env::make_fork_block(*fx.blk112b, 113, 73, consensus);
    fx.tip_map[fx.blk113b->GetHash()] = 5;
}

tlac_core_env::NodeEnvOptions au_node_opts()
{
    tlac_core_env::NodeEnvOptions opts{};
    opts.use_global_args = true;
    opts.create_blocks_dir = false;
    opts.use_xor = true;
    opts.check_blocks = -1;
    opts.activate_best_chain = false;
    opts.flush_all_chainstates = true;
    return opts;
}

struct ObsState {
    int hdr_ready{0};
    int num_cs{1};
    int ibd_tip{0};
    int disk_tip{0};
    int bg_target{0};
    int bg_thash{0};
    int snap_status{0};
    int snap_tip{0};
    int snap_dir{0};
    int active_role{0};
    int has_hist{0};
    int corrupt_bg{0};
    int max_val_height{0};
    int restarted{0};
    int extra_tag{0};
    int extra_val{0};

    bool operator==(const ObsState&) const = default;
};

int MapTip(const Fixtures& fx, const CBlockIndex* tip)
{
    if (!tip) return -1;
    auto it = fx.tip_map.find(tip->GetBlockHash());
    return it != fx.tip_map.end() ? it->second : -1;
}

bool DoActivate(tlac_core_env::CoreNodeEnv& env, const fs::path& snap_path)
{
    FILE* inf = fsbridge::fopen(snap_path, "rb");
    Assert(inf != nullptr);
    AutoFile auto_in{inf};
    node::SnapshotMetadata meta{env.ctx.chainman->GetParams().MessageStart()};
    auto_in >> meta;
    auto res = env.ctx.chainman->ActivateSnapshot(auto_in, meta, false);
    return res.has_value();
}

struct CoreHarness {
    std::string tmpdir;
    Fixtures fx;
    fs::path work_dir;
    tlac_core_env::CoreNodeEnv env;
    int max_val_height{0};
    int restarted{0};

    CoreHarness()
    {
        tmpdir = init_pid_tmp("au_fuzz_tlac");
        BuildFixtures(fx, fs::PathFromString(tmpdir));
        work_dir = fx.root / "work";
    }

    ~CoreHarness()
    {
        env.Stop(false);
        cleanup_pid_tmp();
    }

    void Reset()
    {
        env.Stop(false);
        tlac_core_env::copy_dir(fx.template_dir, work_dir);
        Assert(env.Start(work_dir, au_node_opts()));
        max_val_height = 0;
        restarted = 0;
    }

    ObsState Observe(int extra_tag = 0, int extra_val = 0)
    {
        ChainstateManager& cm = *Assert(env.ctx.chainman);
        LOCK(::cs_main);
        ObsState o;
        o.hdr_ready = cm.m_blockman.LookupBlockIndex(fx.blk110->GetHash()) != nullptr ? 1 : 0;
        o.num_cs = static_cast<int>(cm.m_chainstates.size());
        Chainstate& cs0 = *cm.m_chainstates[0];
        o.ibd_tip = MapTip(fx, cs0.m_chain.Tip());
        o.disk_tip = 0;
        for (const auto& [h, id] : fx.tip_map) {
            const CBlockIndex* p = cm.m_blockman.LookupBlockIndex(h);
            if (p != nullptr && (p->nStatus & BLOCK_HAVE_DATA) && id > o.disk_tip) {
                o.disk_tip = id;
            }
        }
        o.bg_target = cs0.TargetBlockHash().has_value() ? 1 : 0;
        o.bg_thash = cs0.m_target_utxohash.has_value() ? 1 : 0;
        o.snap_status = 0;
        o.snap_tip = 0;
        if (o.num_cs == 2) {
            Chainstate& cs1 = *cm.m_chainstates[1];
            if (cs1.m_assumeutxo == Assumeutxo::UNVALIDATED) o.snap_status = 1;
            else if (cs1.m_assumeutxo == Assumeutxo::VALIDATED) o.snap_status = 2;
            else o.snap_status = 3;
            o.snap_tip = MapTip(fx, cs1.m_chain.Tip());
        }
        o.snap_dir = 0;
        if (fs::exists(env.datadir / "chainstate_snapshot")) o.snap_dir = 1;
        else if (fs::exists(env.datadir / "chainstate_snapshot_INVALID")) o.snap_dir = 2;

        o.active_role = (&cm.CurrentChainstate() == &cs0) ? 0 : 1;
        o.has_hist = (cm.HistoricalChainstate() != nullptr) ? 1 : 0;
        o.corrupt_bg = (o.num_cs == 2 && cs0.CoinsTip().HaveCoin(COutPoint(Txid::FromUint256(uint256::ONE), 0))) ? 1 : 0;
        if (o.active_role == 0) {
            if (o.ibd_tip > max_val_height) max_val_height = o.ibd_tip;
        } else if (o.snap_status == 2) {
            if (o.snap_tip > max_val_height) max_val_height = o.snap_tip;
        }
        o.max_val_height = max_val_height;
        o.restarted = restarted;
        o.extra_tag = extra_tag;
        o.extra_val = extra_val;
        return o;
    }

    ObsState Step(const std::string& act)
    {
        if (act == "SyncHeaders") {
            BlockValidationState state;
            std::vector<CBlockHeader> hdrs{*fx.blk109, *fx.blk110};
            env.ctx.chainman->ProcessNewBlockHeaders(hdrs, true, state);
            return Observe();
        }
        if (act == "ActivateSnapValid") {
            bool ok = DoActivate(env, fx.valid_snap);
            return Observe(1, ok ? 1 : 0);
        }
        if (act == "ActivateSnapBadBase") {
            bool ok = DoActivate(env, fx.bad_base_snap);
            return Observe(1, ok ? 1 : 0);
        }
        if (act == "ActivateSnapBadHash") {
            bool ok = DoActivate(env, fx.bad_hash_snap);
            return Observe(1, ok ? 1 : 0);
        }
        if (act == "CorruptBgCoins") {
            LOCK(::cs_main);
            Chainstate* hist = env.ctx.chainman->HistoricalChainstate();
            if (hist != nullptr) {
                Coin badcoin;
                badcoin.out.nValue = 12345;
                badcoin.nHeight = 1;
                badcoin.out.scriptPubKey.assign(4, 0x51);
                Txid txid = Txid::FromUint256(uint256::ONE);
                hist->CoinsTip().AddCoin(COutPoint(txid, 0), std::move(badcoin), false);
            }
            return Observe();
        }
        if (act == "AdvanceIBD") {
            int cur_ibd = 0;
            {
                LOCK(::cs_main);
                cur_ibd = MapTip(fx, env.ctx.chainman->m_chainstates[0]->m_chain.Tip());
            }
            if (cur_ibd == 0) {
                env.ctx.chainman->ProcessNewBlock(fx.blk109, true, true, nullptr);
            } else if (cur_ibd == 1) {
                env.ctx.chainman->ProcessNewBlock(fx.blk110, true, true, nullptr);
            } else if (cur_ibd == 2) {
                env.ctx.chainman->ProcessNewBlock(fx.blk111a, true, true, nullptr);
            }
            return Observe();
        }
        if (act == "AdvanceSnapA") {
            int cur_tip = 0;
            {
                LOCK(::cs_main);
                cur_tip = MapTip(fx, env.ctx.chainman->ActiveTip());
            }
            if (cur_tip == 2) {
                env.ctx.chainman->ProcessNewBlock(fx.blk111a, true, true, nullptr);
            } else if (cur_tip == 3) {
                env.ctx.chainman->ProcessNewBlock(fx.blk112a, true, true, nullptr);
            }
            return Observe();
        }
        if (act == "ReorgSnapB") {
            env.ctx.chainman->ProcessNewBlock(fx.blk111b, true, true, nullptr);
            env.ctx.chainman->ProcessNewBlock(fx.blk112b, true, true, nullptr);
            env.ctx.chainman->ProcessNewBlock(fx.blk113b, true, true, nullptr);
            return Observe();
        }
        if (act == "Restart") {
            env.Stop(true);
            bool ok = env.Start(work_dir, au_node_opts());
            ++restarted;
            return Observe(2, ok ? 1 : 0);
        }
        std::abort();
    }
};

struct VarIdx {
    int headersReady, numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash;
    int snapStatus, snapTip, snapDir, corruptBg, maxValHeight, restarted, callOk;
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

int status_code(const char* s)
{
    if (std::strcmp(s, "NONE") == 0) return 0;
    if (std::strcmp(s, "UNVALIDATED") == 0) return 1;
    if (std::strcmp(s, "VALIDATED") == 0) return 2;
    if (std::strcmp(s, "INVALID") == 0) return 3;
    std::abort();
}

int dir_code(const char* s)
{
    if (std::strcmp(s, "NONE") == 0) return 0;
    if (std::strcmp(s, "ACTIVE") == 0) return 1;
    if (std::strcmp(s, "INVALID") == 0) return 2;
    std::abort();
}

ObsState ExtractModel(const tlac_v* vs, const std::string& act)
{
    ObsState o;
    o.hdr_ready = as_bool(vs[g_v.headersReady]) ? 1 : 0;
    o.num_cs = as_i32(vs[g_v.numCS]);
    o.ibd_tip = as_i32(vs[g_v.ibdTip]);
    o.disk_tip = as_i32(vs[g_v.diskTip]);
    o.bg_target = as_bool(vs[g_v.bgHasTarget]) ? 1 : 0;
    o.bg_thash = as_bool(vs[g_v.bgHasTargetHash]) ? 1 : 0;
    o.snap_status = status_code(as_cstr(vs[g_v.snapStatus]));
    o.snap_tip = as_i32(vs[g_v.snapTip]);
    o.snap_dir = dir_code(as_cstr(vs[g_v.snapDir]));
    o.active_role = (o.num_cs == 2 && o.snap_status != 3) ? 1 : 0;
    o.has_hist = (o.bg_target && !o.bg_thash) ? 1 : 0;
    o.corrupt_bg = as_bool(vs[g_v.corruptBg]) ? 1 : 0;
    o.max_val_height = as_i32(vs[g_v.maxValHeight]);
    o.restarted = as_i32(vs[g_v.restarted]);
    int call_ok = as_bool(vs[g_v.callOk]) ? 1 : 0;
    if (act == "ActivateSnapValid" || act == "ActivateSnapBadBase" || act == "ActivateSnapBadHash") {
        o.extra_tag = 1;
        o.extra_val = call_ok;
    } else if (act == "Restart") {
        o.extra_tag = 2;
        o.extra_val = call_ok;
    }
    return o;
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    std::atexit(cleanup_all);
    init_model();
    g_v.headersReady = var_index("headersReady");
    g_v.numCS = var_index("numCS");
    g_v.ibdTip = var_index("ibdTip");
    g_v.diskTip = var_index("diskTip");
    g_v.bgHasTarget = var_index("bgHasTarget");
    g_v.bgHasTargetHash = var_index("bgHasTargetHash");
    g_v.snapStatus = var_index("snapStatus");
    g_v.snapTip = var_index("snapTip");
    g_v.snapDir = var_index("snapDir");
    g_v.corruptBg = var_index("corruptBg");
    g_v.maxValHeight = var_index("maxValHeight");
    g_v.callOk = var_index("callOk");
    g_v.restarted = var_index("restarted");
}

int run_bfs_mode()
{
    auto on_reset = [&](size_t) -> bool {
        CoreHarness& h = get_core();
        h.Reset();
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState c_obs = h.Observe();
        ObsState m_obs = ExtractModel(vs.data(), "");
        if (!(c_obs == m_obs)) return mismatch(false, "assumeutxo init mismatch");
        return true;
    };
    auto on_step = [&](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string act = act_name ? act_name : "";
        ObsState c_obs = get_core().Step(act);
        ObsState m_obs = ExtractModel(vs.data(), act);
        if (!(c_obs == m_obs)) {
            return mismatch(false, "assumeutxo mismatch step %zu (%s): core=(ncs=%d ibd=%d dt=%d st=%d tip=%d dir=%d mv=%d ex=%d/%d) model=(ncs=%d ibd=%d dt=%d st=%d tip=%d dir=%d mv=%d ex=%d/%d)",
                            step_idx, act.c_str(),
                            c_obs.num_cs, c_obs.ibd_tip, c_obs.disk_tip, c_obs.snap_status, c_obs.snap_tip, c_obs.snap_dir, c_obs.max_val_height, c_obs.extra_tag, c_obs.extra_val,
                            m_obs.num_cs, m_obs.ibd_tip, m_obs.disk_tip, m_obs.snap_status, m_obs.snap_tip, m_obs.snap_dir, m_obs.max_val_height, m_obs.extra_tag, m_obs.extra_val);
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
        ObsState m_obs = ExtractModel(vs.data(), "");
        if (!(h.Observe() == m_obs)) std::abort();
    };
    auto on_step = [&](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        std::string act = act_name ? act_name : "";
        ObsState c_obs = h.Step(act);
        ObsState m_obs = ExtractModel(vs.data(), act);
        if (!(c_obs == m_obs)) {
            mismatch(true, "assumeutxo fuzz mismatch step %zu (%s): core=(ncs=%d ibd=%d dt=%d st=%d tip=%d dir=%d mv=%d ex=%d/%d) model=(ncs=%d ibd=%d dt=%d st=%d tip=%d dir=%d mv=%d ex=%d/%d)",
                     step_idx, act.c_str(),
                     c_obs.num_cs, c_obs.ibd_tip, c_obs.disk_tip, c_obs.snap_status, c_obs.snap_tip, c_obs.snap_dir, c_obs.max_val_height, c_obs.extra_tag, c_obs.extra_val,
                     m_obs.num_cs, m_obs.ibd_tip, m_obs.disk_tip, m_obs.snap_status, m_obs.snap_tip, m_obs.snap_dir, m_obs.max_val_height, m_obs.extra_tag, m_obs.extra_val);
        }
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
