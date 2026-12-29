#include "../../../tools/fuzz_tlac_common.h"

#include <arith_uint256.h>
#include <chain.h>
#include <consensus/params.h>
#include <deploymentstatus.h>
#include <pow.h>
#include <primitives/block.h>
#include <versionbits.h>
#include <versionbits_impl.h>

#include <algorithm>
#include <array>
#include <deque>
#include <vector>

#ifndef POW_INTERVAL
#define POW_INTERVAL 2
#endif
#ifndef POW_TARGET_SPACING
#define POW_TARGET_SPACING 4
#endif
#ifndef POW_LIMIT
#define POW_LIMIT 512
#endif
#ifndef POW_INIT_BITS
#define POW_INIT_BITS 64
#endif
#ifndef POW_ALLOW_MIN_DIFF
#define POW_ALLOW_MIN_DIFF 0
#endif
#ifndef POW_NO_RETARGET
#define POW_NO_RETARGET 0
#endif
#ifndef POW_ENFORCE_BIP94
#define POW_ENFORCE_BIP94 0
#endif
#ifndef POW_VB_PERIOD
#define POW_VB_PERIOD 2
#endif
#ifndef POW_VB_THRESHOLD
#define POW_VB_THRESHOLD 2
#endif
#ifndef POW_VB_START
#define POW_VB_START 4
#endif
#ifndef POW_VB_TIMEOUT
#define POW_VB_TIMEOUT 16
#endif
#ifndef POW_VB_MINACT
#define POW_VB_MINACT 0
#endif

namespace {

constexpr size_t MAX_STEPS = 32;

struct VarIdx {
    int times = -1;
    int bits = -1;
    int sigs = -1;
    int vbState = -1;
    int vbNext = -1;
    int vbSince = -1;
    int vbStats = -1;
    int depActiveAt = -1;
    int depActiveAfter = -1;
    int depActiveAfterPrev = -1;
    int perm = -1;
};

struct CoreObs {
    uint64_t bits = 0;
    const char* vb_state = "";
    const char* vb_next = "";
    int vb_since = 0;
    BIP9Stats vb_stats{};
    std::vector<bool> vb_sig_blocks;
    bool dep_active_at = false;
    bool dep_active_after = false;
    bool dep_active_after_prev = false;
    std::array<bool, 4> perm{true, true, true, true};
};

VarIdx g_v;
Consensus::Params g_params{};
uint32_t g_init_compact = 0;
bool g_initialized = false;

const char* state_str(ThresholdState s)
{
    switch (s) {
    case ThresholdState::DEFINED: return "DEFINED";
    case ThresholdState::STARTED: return "STARTED";
    case ThresholdState::LOCKED_IN: return "LOCKED_IN";
    case ThresholdState::ACTIVE: return "ACTIVE";
    case ThresholdState::FAILED: return "FAILED";
    }
    return "INVALID";
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;

    g_params = Consensus::Params{};
    g_params.nPowTargetSpacing = POW_TARGET_SPACING;
    g_params.nPowTargetTimespan = static_cast<int64_t>(POW_INTERVAL) * static_cast<int64_t>(POW_TARGET_SPACING);
    g_params.powLimit = ArithToUint256(arith_uint256(static_cast<uint64_t>(POW_LIMIT)));
    g_params.fPowAllowMinDifficultyBlocks = (POW_ALLOW_MIN_DIFF != 0);
    g_params.fPowNoRetargeting = (POW_NO_RETARGET != 0);
    g_params.enforce_BIP94 = (POW_ENFORCE_BIP94 != 0);

    auto& dep = g_params.vDeployments[Consensus::DEPLOYMENT_TESTDUMMY];
    dep.bit = 0;
    dep.nStartTime = POW_VB_START;
    dep.nTimeout = POW_VB_TIMEOUT;
    dep.min_activation_height = POW_VB_MINACT;
    dep.period = POW_VB_PERIOD;
    dep.threshold = POW_VB_THRESHOLD;

    g_init_compact = arith_uint256(static_cast<uint64_t>(POW_INIT_BITS)).GetCompact();

    tlac_common::init_model();

    g_v.times = tlac_common::var_index("times");
    g_v.bits = tlac_common::var_index("bits");
    g_v.sigs = tlac_common::var_index("sigs");
    g_v.vbState = tlac_common::var_index("vbState");
    g_v.vbNext = tlac_common::var_index("vbNext");
    g_v.vbSince = tlac_common::var_index("vbSince");
    g_v.vbStats = tlac_common::var_index("vbStats");
    g_v.depActiveAt = tlac_common::var_index("depActiveAt");
    g_v.depActiveAfter = tlac_common::var_index("depActiveAfter");
    g_v.depActiveAfterPrev = tlac_common::var_index("depActiveAfterPrev");
    g_v.perm = tlac_common::var_index("perm");
}

struct HarnessState {
    std::deque<CBlockIndex> chain;
    ThresholdConditionCache cache;
    VersionBitsCache vb_cache;
    VersionBitsConditionChecker checker{g_params, Consensus::DEPLOYMENT_TESTDUMMY};

    CoreObs reset()
    {
        chain.clear();
        cache.clear();
        vb_cache.Clear();
        CBlockIndex& g = chain.emplace_back();
        g.nHeight = 0;
        g.nTime = 0;
        g.nBits = g_init_compact;
        g.nVersion = VERSIONBITS_TOP_BITS;
        g.pprev = nullptr;
        g.BuildSkip();
        ThresholdState st0 = checker.GetStateFor(nullptr, cache);
        ThresholdState st1 = checker.GetStateFor(&g, cache);
        int since0 = checker.GetStateSinceHeightFor(nullptr, cache);
        std::vector<bool> sig_blocks;
        BIP9Stats stats0 = checker.GetStateStatisticsFor(&g, &sig_blocks);
        bool active_at = DeploymentActiveAt(g, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        bool active_after = DeploymentActiveAfter(&g, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        bool active_after_prev = DeploymentActiveAfter(nullptr, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        arith_uint256 t0;
        t0.SetCompact(g.nBits);
        CoreObs obs{};
        obs.bits = t0.GetLow64();
        obs.vb_state = state_str(st0);
        obs.vb_next = state_str(st1);
        obs.vb_since = since0;
        obs.vb_stats = stats0;
        obs.vb_sig_blocks = std::move(sig_blocks);
        obs.dep_active_at = active_at;
        obs.dep_active_after = active_after;
        obs.dep_active_after_prev = active_after_prev;
        obs.perm = {true, true, true, true};
        return obs;
    }

    CoreObs mine(int64_t nt, bool sig)
    {
        CBlockIndex* prev = &chain.back();
        CBlockHeader hdr;
        hdr.nTime = static_cast<uint32_t>(nt);
        uint32_t next_bits = GetNextWorkRequired(prev, &hdr, g_params);
        arith_uint256 old_t;
        old_t.SetCompact(prev->nBits);
        uint64_t old_v = old_t.GetLow64();
        uint64_t p1 = std::max<uint64_t>(1, old_v / 8);
        uint64_t p2 = old_v * 5;
        uint64_t p3 = (old_v < static_cast<uint64_t>(POW_LIMIT)) ? (old_v + 1) : std::max<uint64_t>(1, old_v - 1);
        int nh = prev->nHeight + 1;
        CoreObs obs{};
        obs.perm[0] = PermittedDifficultyTransition(g_params, nh, prev->nBits, next_bits);
        obs.perm[1] = PermittedDifficultyTransition(g_params, nh, prev->nBits, arith_uint256(p1).GetCompact());
        obs.perm[2] = PermittedDifficultyTransition(g_params, nh, prev->nBits, arith_uint256(p2).GetCompact());
        obs.perm[3] = PermittedDifficultyTransition(g_params, nh, prev->nBits, arith_uint256(p3).GetCompact());
        arith_uint256 t;
        t.SetCompact(next_bits);
        CBlockIndex& cur = chain.emplace_back();
        cur.nHeight = nh;
        cur.nTime = hdr.nTime;
        cur.nBits = next_bits;
        cur.nVersion = sig ? (VERSIONBITS_TOP_BITS | 1) : VERSIONBITS_TOP_BITS;
        cur.pprev = prev;
        cur.BuildSkip();
        ThresholdState st_cur = checker.GetStateFor(prev, cache);
        ThresholdState st_next = checker.GetStateFor(&cur, cache);
        int since_cur = checker.GetStateSinceHeightFor(prev, cache);
        std::vector<bool> sig_blocks;
        BIP9Stats stats_cur = checker.GetStateStatisticsFor(&cur, &sig_blocks);
        bool active_at = DeploymentActiveAt(cur, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        bool active_after = DeploymentActiveAfter(&cur, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        bool active_after_prev = DeploymentActiveAfter(prev, g_params, Consensus::DEPLOYMENT_TESTDUMMY, vb_cache);
        obs.bits = t.GetLow64();
        obs.vb_state = state_str(st_cur);
        obs.vb_next = state_str(st_next);
        obs.vb_since = since_cur;
        obs.vb_stats = stats_cur;
        obs.vb_sig_blocks = std::move(sig_blocks);
        obs.dep_active_at = active_at;
        obs.dep_active_after = active_after;
        obs.dep_active_after_prev = active_after_prev;
        return obs;
    }
};

bool check_refinement(const CoreObs& obs, size_t step, const char* act, bool abort_on_mismatch)
{
    tlac_v v_bits = tlac_common::cur_var(g_v.bits);
    tlac_v v_sigs = tlac_common::cur_var(g_v.sigs);
    tlac_v v_vb_state = tlac_common::cur_var(g_v.vbState);
    tlac_v v_vb_next = tlac_common::cur_var(g_v.vbNext);
    tlac_v v_vb_since = tlac_common::cur_var(g_v.vbSince);
    tlac_v v_vb_stats = tlac_common::cur_var(g_v.vbStats);
    tlac_v v_dep_at = tlac_common::cur_var(g_v.depActiveAt);
    tlac_v v_dep_after = tlac_common::cur_var(g_v.depActiveAfter);
    tlac_v v_dep_after_prev = tlac_common::cur_var(g_v.depActiveAfterPrev);
    tlac_v v_perm = tlac_common::cur_var(g_v.perm);
    int64_t len = static_cast<int64_t>(tlac_v_len(v_bits));

    int64_t m_bits = tlac_common::fcn_int_at(v_bits, len);
    const char* m_vbs = tlac_common::as_cstr(tlac_common::fcn_get_int(v_vb_state, len));
    const char* m_vbn = tlac_common::as_cstr(v_vb_next);
    int64_t m_since = tlac_common::as_int(v_vb_since);
    int64_t m_period = tlac_common::rec_int(v_vb_stats, "period");
    int64_t m_threshold = tlac_common::rec_int(v_vb_stats, "threshold");
    int64_t m_elapsed = tlac_common::rec_int(v_vb_stats, "elapsed");
    int64_t m_count = tlac_common::rec_int(v_vb_stats, "count");
    bool m_possible = tlac_common::rec_bool(v_vb_stats, "possible");
    bool m_dep_at = tlac_common::as_bool(v_dep_at);
    bool m_dep_after = tlac_common::as_bool(v_dep_after);
    bool m_dep_after_prev = tlac_common::as_bool(v_dep_after_prev);
    std::array<bool, 4> m_perm{};
    for (int i = 0; i < 4; ++i) {
        m_perm[i] = tlac_common::fcn_bool_at(v_perm, i + 1);
    }

    bool sig_blocks_ok = (obs.vb_sig_blocks.size() == static_cast<size_t>(m_elapsed));
    if (sig_blocks_ok) {
        int64_t h = len - 1;
        int64_t start_idx = h - (h % POW_VB_PERIOD) + 1;
        for (int64_t i = 0; i < m_elapsed; ++i) {
            if (obs.vb_sig_blocks[static_cast<size_t>(i)] != tlac_common::fcn_bool_at(v_sigs, start_idx + i)) {
                sig_blocks_ok = false;
                break;
            }
        }
    }

    bool stats_ok = (static_cast<uint32_t>(m_period) == obs.vb_stats.period &&
                     static_cast<uint32_t>(m_threshold) == obs.vb_stats.threshold &&
                     static_cast<uint32_t>(m_elapsed) == obs.vb_stats.elapsed &&
                     static_cast<uint32_t>(m_count) == obs.vb_stats.count &&
                     m_possible == obs.vb_stats.possible &&
                     sig_blocks_ok);

    if (static_cast<uint64_t>(m_bits) != obs.bits ||
        std::strcmp(m_vbs, obs.vb_state) != 0 ||
        std::strcmp(m_vbn, obs.vb_next) != 0 ||
        m_since != obs.vb_since ||
        !stats_ok ||
        m_dep_at != obs.dep_active_at ||
        m_dep_after != obs.dep_active_after ||
        m_dep_after_prev != obs.dep_active_after_prev ||
        m_perm != obs.perm) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "step %zu (%s): mismatch model=(%lld,%s,%s,since=%lld,stats=%lld/%lld/%lld/%lld/%d,dep=%d/%d/%d,%d%d%d%d) core=(%llu,%s,%s,since=%d,stats=%u/%u/%u/%u/%d,dep=%d/%d/%d,%d%d%d%d)",
                                     step, act,
                                     static_cast<long long>(m_bits), m_vbs, m_vbn,
                                     static_cast<long long>(m_since),
                                     static_cast<long long>(m_period), static_cast<long long>(m_threshold),
                                     static_cast<long long>(m_elapsed), static_cast<long long>(m_count),
                                     m_possible ? 1 : 0,
                                     m_dep_at ? 1 : 0, m_dep_after ? 1 : 0, m_dep_after_prev ? 1 : 0,
                                     m_perm[0], m_perm[1], m_perm[2], m_perm[3],
                                     static_cast<unsigned long long>(obs.bits), obs.vb_state, obs.vb_next,
                                     obs.vb_since,
                                     obs.vb_stats.period, obs.vb_stats.threshold,
                                     obs.vb_stats.elapsed, obs.vb_stats.count,
                                     obs.vb_stats.possible ? 1 : 0,
                                     obs.dep_active_at ? 1 : 0, obs.dep_active_after ? 1 : 0, obs.dep_active_after_prev ? 1 : 0,
                                     obs.perm[0], obs.perm[1], obs.perm[2], obs.perm[3]);
    }
    return true;
}

bool apply_step(HarnessState& st, const char* act, CoreObs& obs)
{
    if (std::strcmp(act, "Mine") != 0 && std::strcmp(act, "Next") != 0) {
        return false;
    }
    tlac_v v_times = tlac_common::cur_var(g_v.times);
    tlac_v v_sigs = tlac_common::cur_var(g_v.sigs);
    int64_t len = static_cast<int64_t>(tlac_v_len(v_times));
    int64_t nt = tlac_common::fcn_int_at(v_times, len);
    bool sig = tlac_common::fcn_bool_at(v_sigs, len);
    obs = st.mine(nt, sig);
    return true;
}

int run_bfs_mode()
{
    HarnessState st;
    return tlac_common::run_bfs(
        [&](size_t) {
            CoreObs obs = st.reset();
            return check_refinement(obs, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            CoreObs obs{};
            if (!apply_step(st, act, obs)) {
                return tlac_common::mismatch(false, "unknown action: %s", act);
            }
            return check_refinement(obs, step_idx, act, false);
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    HarnessState st;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            CoreObs obs = st.reset();
            check_refinement(obs, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            CoreObs obs{};
            if (!apply_step(st, act, obs)) {
                tlac_common::mismatch(true, "unknown action: %s", act);
            }
            check_refinement(obs, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
