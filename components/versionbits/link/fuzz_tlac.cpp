#include "../../../tools/fuzz_tlac_common.h"

#include <array>
#include <cstdint>
#include <cstring>
#include <optional>
#include <string>
#include <vector>

#include <chain.h>
#include <consensus/params.h>
#define private public
#include <versionbits.h>
#undef private
#include <deploymentstatus.h>
#include <versionbits_impl.h>

#ifndef VB_NBLOCKS
#define VB_NBLOCKS 7
#endif
#ifndef VB_PARS
#define VB_PARS {-1, 0, 1, 2, 3, 1, 5}
#endif
#ifndef VB_HEIGHTS
#define VB_HEIGHTS {0, 1, 2, 3, 4, 2, 3}
#endif
#ifndef VB_PERIOD
#define VB_PERIOD 2
#endif
#ifndef VB_THRESHOLD
#define VB_THRESHOLD 2
#endif
#ifndef VB_START
#define VB_START 4
#endif
#ifndef VB_TIMEOUT
#define VB_TIMEOUT 8
#endif
#ifndef VB_MINACT
#define VB_MINACT 0
#endif
#ifndef VB_BURIED_H
#define VB_BURIED_H 2
#endif

namespace {

using namespace tlac_common;

constexpr int CFG_N = VB_NBLOCKS;
constexpr std::array<int, CFG_N> CFG_PARS = VB_PARS;
constexpr std::array<int, CFG_N> CFG_HEIGHTS = VB_HEIGHTS;
constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int known = -1;
    int bTime = -1;
    int bSig = -1;
    int state = -1;
    int since = -1;
    int cache = -1;
    int obs = -1;
    int linkStats = -1;
};

struct StepObs {
    int kind = 0;
    int blk = -1;
    const char* q_st = "NONE";
    int q_since = -1;
    uint32_t elapsed = 0;
    uint32_t count = 0;
    bool possible = false;
    bool sig_next = false;
    bool bip9_at = false;
    bool bip9_after = false;
    bool buried_at = false;
    bool buried_after = false;
    std::string info_cur;
    std::string info_next;
    int info_since = -1;
    int info_act_since = -1;
    bool info_has_stats = false;
    uint32_t info_threshold = 0;
    bool info_possible = false;
    size_t sig_vec_len = 0;
    bool sig_vec_ok = true;
    bool bip9_enabled = false;
    bool buried_enabled = false;
};

VarIdx g_v;
Consensus::Params g_params{};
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

const char* lower_state(const std::string& upper)
{
    if (upper == "DEFINED") return "defined";
    if (upper == "STARTED") return "started";
    if (upper == "LOCKED_IN") return "locked_in";
    if (upper == "ACTIVE") return "active";
    if (upper == "FAILED") return "failed";
    return "invalid";
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;

    g_params = Consensus::Params{};
    g_params.CSVHeight = VB_BURIED_H;
    auto& dep = g_params.vDeployments[Consensus::DEPLOYMENT_TESTDUMMY];
    dep.bit = 0;
    dep.nStartTime = VB_START;
    dep.nTimeout = VB_TIMEOUT;
    dep.min_activation_height = VB_MINACT;
    dep.period = VB_PERIOD;
    dep.threshold = VB_THRESHOLD;

    init_model();
    g_v.known = var_index("known");
    g_v.bTime = var_index("bTime");
    g_v.bSig = var_index("bSig");
    g_v.state = var_index("state");
    g_v.since = var_index("since");
    g_v.cache = var_index("cache");
    g_v.obs = var_index("obs");
    g_v.linkStats = var_index("linkStats");
}

struct HarnessState {
    std::array<std::optional<CBlockIndex>, CFG_N> blocks{};
    std::array<bool, CFG_N> present{};
    VersionBitsCache vbcache{};
    VersionBitsConditionChecker checker{g_params, Consensus::DEPLOYMENT_TESTDUMMY};

    void reset()
    {
        for (int i = 0; i < CFG_N; ++i) {
            blocks[i].reset();
            present[i] = false;
        }
        vbcache.Clear();
        CBlockIndex& g = blocks[0].emplace();
        g.nHeight = 0;
        g.nTime = 0;
        g.nVersion = VERSIONBITS_TOP_BITS;
        g.pprev = nullptr;
        g.BuildSkip();
        present[0] = true;
    }

    void mine(int b, int64_t t, bool sig)
    {
        int p = CFG_PARS[b];
        CBlockIndex& cur = blocks[b].emplace();
        cur.nHeight = CFG_HEIGHTS[b];
        cur.nTime = static_cast<uint32_t>(t);
        cur.nVersion = sig ? (VERSIONBITS_TOP_BITS | 1) : VERSIONBITS_TOP_BITS;
        cur.pprev = (p >= 0) ? &(*blocks[p]) : nullptr;
        cur.BuildSkip();
        present[b] = true;
    }
};

bool check_cache(const HarnessState& st, tlac_v v_cache, size_t step, const char* act, bool abort_on_mismatch)
{
    const auto& cmap = st.vbcache.m_caches[Consensus::DEPLOYMENT_TESTDUMMY];
    size_t model_non_none = 0;

    {
        std::string m_val = fcn_str_at(v_cache, -1);
        auto it = cmap.find(nullptr);
        const char* c_val = (it == cmap.end()) ? "NONE" : state_str(it->second);
        if (m_val != "NONE") ++model_non_none;
        if (m_val != c_val) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): cache[-1] mismatch model=%s core=%s",
                            step, act, m_val.c_str(), c_val);
        }
    }
    for (int b = 0; b < CFG_N; ++b) {
        std::string m_val = fcn_str_at(v_cache, b);
        const CBlockIndex* ptr = st.present[b] ? &(*st.blocks[b]) : nullptr;
        auto it = (ptr != nullptr) ? cmap.find(ptr) : cmap.end();
        const char* c_val = (it == cmap.end()) ? "NONE" : state_str(it->second);
        if (m_val != "NONE") ++model_non_none;
        if (m_val != c_val) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): cache[%d] mismatch model=%s core=%s",
                            step, act, b, m_val.c_str(), c_val);
        }
    }
    if (model_non_none != cmap.size()) {
        return mismatch(abort_on_mismatch,
                        "step %zu (%s): cache size mismatch model=%zu core=%zu",
                        step, act, model_non_none, cmap.size());
    }
    return true;
}

bool check_refinement(HarnessState& st, const StepObs& sobs, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 16> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    for (int b = 0; b < CFG_N; ++b) {
        bool m_known = set_contains_int(vs[g_v.known], b);
        if (m_known != st.present[b]) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): block %d known mismatch model=%d core=%d",
                            step, act, b, (int)m_known, (int)st.present[b]);
        }
    }

    if (!check_cache(st, vs[g_v.cache], step, act, abort_on_mismatch)) {
        return false;
    }

    if (sobs.kind == 0) {
        ThresholdConditionCache tmp_cache;
        for (int b = 0; b < CFG_N; ++b) {
            if (!st.present[b]) continue;
            ThresholdState c_st = st.checker.GetStateFor(&(*st.blocks[b]), tmp_cache);
            int c_sh = st.checker.GetStateSinceHeightFor(&(*st.blocks[b]), tmp_cache);
            std::string m_st = fcn_str_at(vs[g_v.state], b);
            int m_sh = static_cast<int>(fcn_int_at(vs[g_v.since], b));
            if (m_st != state_str(c_st) || m_sh != c_sh) {
                return mismatch(abort_on_mismatch,
                                "step %zu (%s): block %d state/since mismatch model=(%s,%d) core=(%s,%d)",
                                step, act, b, m_st.c_str(), m_sh, state_str(c_st), c_sh);
            }
        }
        return true;
    }

    tlac_v v_obs = vs[g_v.obs];
    tlac_v v_ls = vs[g_v.linkStats];
    int m_blk = static_cast<int>(rec_int(v_obs, "blk"));
    uint32_t m_el = static_cast<uint32_t>(rec_int(v_ls, "elapsed"));
    uint32_t m_cnt = static_cast<uint32_t>(rec_int(v_ls, "count"));
    bool m_poss = rec_bool(v_ls, "possible");
    bool m_sig_next = rec_bool(v_ls, "sigNext");

    if (m_blk != sobs.blk || m_el != sobs.elapsed || m_cnt != sobs.count ||
        m_poss != sobs.possible || m_sig_next != sobs.sig_next) {
        return mismatch(abort_on_mismatch,
                        "step %zu (%s): stats mismatch model=(blk=%d el=%u cnt=%u poss=%d sig=%d) core=(blk=%d el=%u cnt=%u poss=%d sig=%d)",
                        step, act, m_blk, m_el, m_cnt, (int)m_poss, (int)m_sig_next,
                        sobs.blk, sobs.elapsed, sobs.count, (int)sobs.possible, (int)sobs.sig_next);
    }

    if (sobs.kind == 1) {
        std::string m_st = rec_str(v_obs, "st");
        int m_sh = static_cast<int>(rec_int(v_obs, "sh"));
        if (m_st != sobs.q_st || m_sh != sobs.q_since || sobs.sig_vec_len != sobs.elapsed || !sobs.sig_vec_ok) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): QueryState(%d) mismatch model=(%s,%d) core=(%s,%d) sigvec=%zu ok=%d",
                            step, act, sobs.blk, m_st.c_str(), m_sh, sobs.q_st, sobs.q_since, sobs.sig_vec_len, (int)sobs.sig_vec_ok);
        }
        return true;
    }

    if (sobs.kind == 2) {
        bool m_b9_at = rec_bool(v_obs, "bip9At");
        bool m_b9_aft = rec_bool(v_obs, "bip9After");
        bool m_bu_at = rec_bool(v_obs, "buriedAt");
        bool m_bu_aft = rec_bool(v_obs, "buriedAfter");
        std::string m_icur = rec_str(v_ls, "infoCur");
        std::string m_inxt = rec_str(v_ls, "infoNext");
        int m_ish = static_cast<int>(rec_int(v_ls, "infoSince"));
        int m_ias = static_cast<int>(rec_int(v_ls, "infoActSince"));

        bool exp_b9_en = (VB_START != Consensus::BIP9Deployment::NEVER_ACTIVE);
        if (sobs.bip9_enabled != exp_b9_en || !sobs.buried_enabled) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): DeploymentEnabled mismatch bip9=%d (exp=%d) buried=%d",
                            step, act, (int)sobs.bip9_enabled, (int)exp_b9_en, (int)sobs.buried_enabled);
        }

        bool exp_has_stats = (m_icur == "STARTED" || m_icur == "LOCKED_IN");
        uint32_t exp_thr = (m_icur == "LOCKED_IN") ? 0u : static_cast<uint32_t>(VB_THRESHOLD);
        bool exp_poss = (m_icur == "LOCKED_IN") ? false : m_poss;

        if (m_b9_at != sobs.bip9_at || m_b9_aft != sobs.bip9_after ||
            m_bu_at != sobs.buried_at || m_bu_aft != sobs.buried_after ||
            std::strcmp(lower_state(m_icur), sobs.info_cur.c_str()) != 0 ||
            std::strcmp(lower_state(m_inxt), sobs.info_next.c_str()) != 0 ||
            m_ish != sobs.info_since || m_ias != sobs.info_act_since ||
            sobs.info_has_stats != exp_has_stats ||
            (sobs.info_has_stats && (sobs.info_threshold != exp_thr || sobs.info_possible != exp_poss))) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): QueryDeployStatus(%d) mismatch model=(b9=%d/%d bu=%d/%d info=%s/%s sh=%d as=%d) core=(b9=%d/%d bu=%d/%d info=%s/%s sh=%d as=%d)",
                            step, act, sobs.blk,
                            (int)m_b9_at, (int)m_b9_aft, (int)m_bu_at, (int)m_bu_aft,
                            m_icur.c_str(), m_inxt.c_str(), m_ish, m_ias,
                            (int)sobs.bip9_at, (int)sobs.bip9_after, (int)sobs.buried_at, (int)sobs.buried_after,
                            sobs.info_cur.c_str(), sobs.info_next.c_str(), sobs.info_since, sobs.info_act_since);
        }
        return true;
    }

    return false;
}

bool apply_action(HarnessState& st, const char* act, StepObs& sobs)
{
    sobs = StepObs{};
    if (std::strcmp(act, "LClearCache") == 0) {
        st.vbcache.Clear();
        sobs.kind = 0;
        return true;
    }
    if (std::strncmp(act, "MineBlock_", 10) == 0) {
        int b = std::atoi(act + 10);
        if (b <= 0 || b >= CFG_N) return false;
        tlac_v v_bt = cur_var(g_v.bTime);
        tlac_v v_bs = cur_var(g_v.bSig);
        int64_t t = fcn_int_at(v_bt, b);
        bool sig = fcn_bool_at(v_bs, b);
        st.mine(b, t, sig);
        sobs.kind = 0;
        return true;
    }
    if (std::strncmp(act, "QueryState_", 11) == 0) {
        int b = std::atoi(act + 11);
        if (b < 0 || b >= CFG_N || !st.present[b]) return false;
        auto& cmap = st.vbcache.m_caches[Consensus::DEPLOYMENT_TESTDUMMY];
        const CBlockIndex* bp = &(*st.blocks[b]);
        ThresholdState qst = st.checker.GetStateFor(bp, cmap);
        int qsh = st.checker.GetStateSinceHeightFor(bp, cmap);
        std::vector<bool> sig_vec;
        BIP9Stats stats = st.checker.GetStateStatisticsFor(bp, &sig_vec);
        BIP9Stats stats_null = st.checker.GetStateStatisticsFor(bp, nullptr);
        bool sig_ok = (sig_vec.size() == stats.elapsed &&
                       stats.elapsed == stats_null.elapsed &&
                       stats.count == stats_null.count &&
                       stats.possible == stats_null.possible);
        if (sig_ok) {
            tlac_v v_bs = cur_var(g_v.bSig);
            int cur_b = b;
            for (uint32_t k = stats.elapsed; k > 0; --k) {
                if (cur_b < 0 || !st.present[cur_b]) {
                    sig_ok = false;
                    break;
                }
                bool exp_sig = fcn_bool_at(v_bs, cur_b);
                if (sig_vec[k - 1] != exp_sig) {
                    sig_ok = false;
                    break;
                }
                cur_b = CFG_PARS[cur_b];
            }
        }
        int32_t ver = st.vbcache.ComputeBlockVersion(bp, g_params);

        sobs.kind = 1;
        sobs.blk = b;
        sobs.q_st = state_str(qst);
        sobs.q_since = qsh;
        sobs.elapsed = stats.elapsed;
        sobs.count = stats.count;
        sobs.possible = stats.possible;
        sobs.sig_next = ((ver & 1) != 0);
        sobs.sig_vec_len = sig_vec.size();
        sobs.sig_vec_ok = sig_ok;
        return true;
    }
    if (std::strncmp(act, "QueryDeployStatus_", 18) == 0) {
        int b = std::atoi(act + 18);
        if (b < 0 || b >= CFG_N || !st.present[b]) return false;

        const CBlockIndex& bref = *st.blocks[b];
        bool b9_at = DeploymentActiveAt(bref, g_params, Consensus::DEPLOYMENT_TESTDUMMY, st.vbcache);
        bool b9_aft = DeploymentActiveAfter(&bref, g_params, Consensus::DEPLOYMENT_TESTDUMMY, st.vbcache);
        bool bu_at = DeploymentActiveAt(bref, g_params, Consensus::DEPLOYMENT_CSV, st.vbcache);
        bool bu_aft = DeploymentActiveAfter(&bref, g_params, Consensus::DEPLOYMENT_CSV, st.vbcache);
        bool b9_en = DeploymentEnabled(g_params, Consensus::DEPLOYMENT_TESTDUMMY);
        bool bu_en = DeploymentEnabled(g_params, Consensus::DEPLOYMENT_CSV);
        BIP9Info info = st.vbcache.Info(bref, g_params, Consensus::DEPLOYMENT_TESTDUMMY);
        BIP9Stats stats = st.checker.GetStateStatisticsFor(&bref, nullptr);
        int32_t ver = st.vbcache.ComputeBlockVersion(&bref, g_params);

        sobs.kind = 2;
        sobs.blk = b;
        sobs.elapsed = stats.elapsed;
        sobs.count = stats.count;
        sobs.possible = stats.possible;
        sobs.sig_next = ((ver & 1) != 0);
        sobs.bip9_at = b9_at;
        sobs.bip9_after = b9_aft;
        sobs.buried_at = bu_at;
        sobs.buried_after = bu_aft;
        sobs.info_cur = info.current_state;
        sobs.info_next = info.next_state;
        sobs.info_since = info.since;
        sobs.info_act_since = info.active_since.has_value() ? *info.active_since : -1;
        sobs.info_has_stats = info.stats.has_value();
        if (info.stats.has_value()) {
            sobs.info_threshold = info.stats->threshold;
            sobs.info_possible = info.stats->possible;
        }
        sobs.bip9_enabled = b9_en;
        sobs.buried_enabled = bu_en;
        return true;
    }
    return false;
}

int run_bfs_mode()
{
    HarnessState st;
    auto on_reset = [&](size_t) -> bool {
        st.reset();
        StepObs sobs{};
        return check_refinement(st, sobs, 0, "Init", false);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        StepObs sobs{};
        if (!apply_action(st, act, sobs)) {
            return mismatch(false, "unknown action: %s", act);
        }
        return check_refinement(st, sobs, step_idx, act, false);
    };
    return run_bfs(on_reset, on_step);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    HarnessState st;
    auto on_reset = [&](size_t) {
        st.reset();
        StepObs sobs{};
        check_refinement(st, sobs, 0, "Init", true);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        StepObs sobs{};
        if (!apply_action(st, act, sobs)) {
            mismatch(true, "unknown action: %s", act);
        }
        check_refinement(st, sobs, step_idx, act, true);
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
