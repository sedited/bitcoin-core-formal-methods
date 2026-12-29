#include "../../../tools/fuzz_tlac_common.h"
#include "fuzz_tlac_common.h"

#include <algorithm>
#include <atomic>
#include <cmath>
#include <limits>

#include <chainparamsbase.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <kernel/mempool_entry.h>
#include <policy/feerate.h>
#include <policy/fees/estimator_args.h>
#include <random.h>
#include <streams.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/fs.h>

#define private public
#include <policy/fees/block_policy_estimator.h>
#undef private

namespace {

using namespace fee_tlac;
using namespace tlac_common;

struct VarIdx {
    int readOk{-1};
    int estState{-1};
    int readCase{-1};
    int rounderCase{-1};
    int migrateCase{-1};
    int rounderOut{-1};
    int migrateLegacyAfter{-1};
    int migrateBlockAfter{-1};
    int migrateBlockSrc{-1};
};

VarIdx g_v;
bool g_initialized = false;
uint64_t g_case_seq = 0;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    SelectBaseParams(ChainType::MAIN);
    init_model();
    g_v.readOk = var_index("readOk");
    g_v.estState = var_index("estState");
    g_v.readCase = var_index("readCase");
    g_v.rounderCase = var_index("rounderCase");
    g_v.migrateCase = var_index("migrateCase");
    g_v.rounderOut = var_index("rounderOut");
    g_v.migrateLegacyAfter = var_index("migrateLegacyAfter");
    g_v.migrateBlockAfter = var_index("migrateBlockAfter");
    g_v.migrateBlockSrc = var_index("migrateBlockSrc");
}

struct ScopedCaseDir {
    fs::path path;
    ScopedCaseDir()
    {
        fs::path root = fs::PathFromString(init_pid_tmp("feeest_pr_tlac"));
        path = root / fs::PathFromString("c_" + std::to_string(++g_case_seq));
        fs::create_directories(path);
    }
    ~ScopedCaseDir()
    {
        std::error_code ec;
        fs::remove_all(path, ec);
    }
};

std::vector<double> encode_buckets(int64_t n, bool has_inf, bool sorted)
{
    std::vector<double> out;
    const int64_t finite = has_inf ? n - 1 : n;
    for (int64_t i = 0; i < finite; ++i) {
        out.push_back(i == 0 ? 100.0 : i == 1 ? 200.0 : 500.0 + 100.0 * static_cast<double>(i - 2));
    }
    if (has_inf) out.push_back(1e99);
    if (!sorted) std::reverse(out.begin(), out.end());
    return out;
}

StatsSpec encode_stats(size_t nb, int64_t max_confirms, unsigned int default_scale, int64_t scale_field, double decay)
{
    unsigned int scale = default_scale;
    int64_t periods = 0;
    if (scale_field == 0) {
        scale = 0;
        periods = max_confirms;
    } else if (max_confirms % default_scale == 0) {
        periods = max_confirms / default_scale;
    } else {
        scale = 1;
        periods = max_confirms;
    }
    StatsSpec st = make_zero_stats(nb, static_cast<size_t>(periods), scale == 0 ? 1 : scale, decay);
    st.scale = scale;
    return st;
}

double encode_decay(const std::string& kind)
{
    if (kind == "ok") return 0.5;
    if (kind == "zero") return 0.0;
    if (kind == "one") return 1.0;
    if (kind == "nan") return std::numeric_limits<double>::quiet_NaN();
    std::abort();
}

struct EstObs {
    unsigned int best{0};
    unsigned int h_first{0};
    unsigned int h_best{0};
    size_t n_buckets{0};
    unsigned int s_max{0};
    unsigned int m_max{0};
    unsigned int l_max{0};
    bool nan_short{false};
};

EstObs observe_estimator(const CBlockPolicyEstimator& est)
{
    EstObs o;
    {
        LOCK(est.m_cs_fee_estimator);
        o.best = est.nBestSeenHeight;
        o.h_first = est.historicalFirst;
        o.h_best = est.historicalBest;
        o.n_buckets = est.buckets.size();
    }
    o.s_max = est.HighestTargetTracked(FeeEstimateHorizon::SHORT_HALFLIFE);
    o.m_max = est.HighestTargetTracked(FeeEstimateHorizon::MED_HALFLIFE);
    o.l_max = est.HighestTargetTracked(FeeEstimateHorizon::LONG_HALFLIFE);
    MallocGuard mg;
    size_t raw_sz = 0;
    FILE* mf = open_memstream(&mg.ptr, &raw_sz);
    if (!mf) std::abort();
    AutoFile af{mf};
    if (!est.Write(af)) std::abort();
    if (af.fclose() != 0) std::abort();
    SpanReader sr{std::as_bytes(std::span{mg.ptr, raw_sz})};
    int ver;
    unsigned int b, f, h;
    std::vector<double> bk;
    StatsSpec med, shrt;
    sr >> ver >> b >> f >> h;
    sr >> Using<VectorFormatter<EncDoubleFmt>>(bk);
    read_stats_spec(sr, med);
    read_stats_spec(sr, shrt);
    o.nan_short = std::isnan(shrt.decay);
    return o;
}

bool run_read_case(bool abort_on_fail)
{
    tlac_v c = cur_var(g_v.readCase);
    if (rec_int(c, "initFirstRec") != 0 || rec_int(c, "initMapSz") != 0) {
        return mismatch(abort_on_fail, "read case %s needs prior estimator state, not encoded", rec_str(c, "id").c_str());
    }
    ScopedCaseDir td;
    fs::path p = td.path / "read_case.dat";
    const size_t nb = static_cast<size_t>(rec_int(c, "nBuckets"));
    const double decay = encode_decay(rec_str(c, "decayKind"));
    const int64_t scale_field = rec_int(c, "scale");
    FileSpec spec;
    spec.version = static_cast<int>(rec_int(c, "ver"));
    spec.best_seen = static_cast<unsigned int>(rec_int(c, "best"));
    spec.hist_first = static_cast<unsigned int>(rec_int(c, "hFirst"));
    spec.hist_best = static_cast<unsigned int>(rec_int(c, "hBest"));
    spec.buckets = encode_buckets(rec_int(c, "nBuckets"), rec_bool(c, "hasInf"), rec_bool(c, "sorted"));
    spec.shrt = encode_stats(nb, rec_int(c, "sMax"), 1, scale_field, decay);
    spec.med = encode_stats(nb, rec_int(c, "mMax"), 2, scale_field, decay);
    spec.lng = encode_stats(nb, rec_int(c, "lMax"), 4, scale_field, decay);
    if (!rec_bool(c, "vecMatch")) spec.med.tx_ct_avg.pop_back();
    if (!write_file_spec(p, spec)) std::abort();
    fs::last_write_time(p, fs::file_time_type::clock::now() - std::chrono::hours{rec_int(c, "fileAge")});

    CBlockPolicyEstimator est(p, rec_bool(c, "readStale"));
    const EstObs o = observe_estimator(est);
    tlac_v m = cur_var(g_v.estState);
    const bool m_nan = as_bool(cur_var(g_v.readOk)) && rec_str(c, "decayKind") == "nan";
    if (o.nan_short != m_nan ||
        static_cast<int64_t>(o.best) != rec_int(m, "best") ||
        static_cast<int64_t>(o.h_first) != rec_int(m, "hFirst") ||
        static_cast<int64_t>(o.h_best) != rec_int(m, "hBest") ||
        static_cast<int64_t>(o.n_buckets) != rec_int(m, "nBuckets") ||
        static_cast<int64_t>(o.s_max) != rec_int(m, "sMax") ||
        static_cast<int64_t>(o.m_max) != rec_int(m, "mMax") ||
        static_cast<int64_t>(o.l_max) != rec_int(m, "lMax")) {
        return mismatch(abort_on_fail, "read case %s: model nan=%d best=%lld nb=%lld max=%lld/%lld/%lld core nb=%zu best=%u hf=%u hb=%u nan=%d max=%u/%u/%u",
                        rec_str(c, "id").c_str(), m_nan ? 1 : 0,
                        static_cast<long long>(rec_int(m, "best")), static_cast<long long>(rec_int(m, "nBuckets")),
                        static_cast<long long>(rec_int(m, "sMax")), static_cast<long long>(rec_int(m, "mMax")),
                        static_cast<long long>(rec_int(m, "lMax")),
                        o.n_buckets, o.best, o.h_first, o.h_best, o.nan_short ? 1 : 0, o.s_max, o.m_max, o.l_max);
    }
    return true;
}

bool run_rounder_case(bool abort_on_fail)
{
    tlac_v c = cur_var(g_v.rounderCase);
    const CAmount min_inc = rec_int(c, "minInc");
    const CAmount inp = rec_int(c, "inp");
    const uint32_t want_mod = static_cast<uint32_t>(rec_int(c, "rmod"));

    uint256 seed{};
    bool found = false;
    for (uint32_t s = 1; s < 1000 && !found; ++s) {
        seed.SetNull();
        seed.data()[0] = static_cast<unsigned char>(s & 0xff);
        seed.data()[1] = static_cast<unsigned char>((s >> 8) & 0xff);
        FastRandomContext probe(seed);
        found = (probe.rand32() % 3) == want_mod;
    }
    if (!found) std::abort();
    FastRandomContext rng(seed);
    FeeFilterRounder rounder(CFeeRate(min_inc), rng);
    CAmount out = rounder.round(inp);
    int64_t m_out = as_int(cur_var(g_v.rounderOut));
    if (out != m_out) {
        return mismatch(abort_on_fail, "rounder case %s: model=%lld core=%lld", rec_str(c, "id").c_str(),
                        static_cast<long long>(m_out), static_cast<long long>(out));
    }
    return true;
}

int read_marker(const fs::path& p)
{
    AutoFile f{fsbridge::fopen(p, "rb")};
    if (f.IsNull()) std::abort();
    int v = 0;
    f >> v;
    return v;
}

bool run_migrate_case(bool abort_on_fail)
{
    tlac_v c = cur_var(g_v.migrateCase);
    ScopedCaseDir td;
    ArgsManager args;
    args.ForceSetArg("-datadir", fs::PathToString(td.path));
    fs::path blk_path = BlockPolicyFeeEstPath(args);
    fs::path leg_path = td.path / "fee_estimates.dat";
    constexpr int LEGACY_MARK = 123;
    constexpr int BLOCK_MARK = 456;

    if (rec_bool(c, "leg")) {
        AutoFile f{fsbridge::fopen(leg_path, "wb")};
        if (f.IsNull()) std::abort();
        f << LEGACY_MARK;
        if (f.fclose() != 0) std::abort();
    }
    if (rec_bool(c, "blk")) {
        fs::create_directories(blk_path.parent_path());
        AutoFile f{fsbridge::fopen(blk_path, "wb")};
        if (f.IsNull()) std::abort();
        f << BLOCK_MARK;
        if (f.fclose() != 0) std::abort();
    }

    MaybeMigrateLegacyFeeEstimates(args);
    bool leg_after = fs::exists(leg_path);
    bool blk_after = fs::exists(blk_path);
    std::string src = "none";
    if (blk_after) {
        int mark = read_marker(blk_path);
        src = mark == BLOCK_MARK ? "block" : mark == LEGACY_MARK ? "legacy" : "other";
    }
    bool m_leg = as_bool(cur_var(g_v.migrateLegacyAfter));
    bool m_blk = as_bool(cur_var(g_v.migrateBlockAfter));
    std::string m_src = as_str(cur_var(g_v.migrateBlockSrc));
    if (leg_after != m_leg || blk_after != m_blk || src != m_src) {
        return mismatch(abort_on_fail, "migrate case %s: model leg=%d blk=%d src=%s core leg=%d blk=%d src=%s",
                        rec_str(c, "id").c_str(), m_leg ? 1 : 0, m_blk ? 1 : 0, m_src.c_str(),
                        leg_after ? 1 : 0, blk_after ? 1 : 0, src.c_str());
    }
    return true;
}

bool dispatch_step(const char* act, bool abort_on_fail)
{
    if (std::strcmp(act, "StepRead") == 0) return run_read_case(abort_on_fail);
    if (std::strcmp(act, "StepRounder") == 0) return run_rounder_case(abort_on_fail);
    if (std::strcmp(act, "StepMigrate") == 0) return run_migrate_case(abort_on_fail);
    return false;
}

int run_bfs_mode()
{
    return run_bfs(
        [](size_t) { return true; },
        [](const char* act, size_t) { return dispatch_step(act, false); },
        []() { cleanup_pid_tmp(); });
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    return run_fuzz_trace(
        data, size, 1, false,
        [](size_t) {},
        [](const char* act, size_t) {
            if (!dispatch_step(act, true)) std::abort();
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
