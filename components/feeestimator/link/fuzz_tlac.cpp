#include "../../../tools/fuzz_tlac_common.h"
#include "fuzz_tlac_common.h"

#include <array>
#include <cmath>
#include <fstream>
#include <iterator>
#include <memory>
#include <span>

#include <chainparamsbase.h>
#include <consensus/amount.h>
#include <kernel/mempool_entry.h>
#include <policy/feerate.h>
#include <policy/policy.h>
#include <primitives/transaction.h>
#include <primitives/transaction_identifier.h>
#include <sync.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/fees.h>
#include <util/fs.h>

#define private public
#include <policy/fees/block_policy_estimator.h>
#undef private

#ifndef FEE_PRESET
#define FEE_PRESET "empty"
#endif

namespace {

using namespace fee_tlac;
using namespace tlac_common;

constexpr size_t MAX_STEPS = 32;

struct VarIdx {
    int nBestSeenHeight{-1};
    int firstRecordedHeight{-1};
    int historicalFirst{-1};
    int historicalBest{-1};
    int mapMemPoolTxs{-1};
    int shortStats{-1};
    int medStats{-1};
    int longStats{-1};
    int trackedTxs{-1};
    int untrackedTxs{-1};
    int disk{-1};
    int lastQuery{-1};
    int lastAct{-1};
};

struct TxRec {
    CTransactionRef tx;
    CAmount fee;
    unsigned int height;
};

struct FeeRateObs {
    bool ok{false};
    int64_t num{0};
    int64_t den{0};
    int64_t tgt{0};
    std::string type;
};

struct QueryObs {
    bool valid{false};
    int64_t econ_fee{0};
    int64_t cons_fee{0};
    std::string econ_reason;
    std::string cons_reason;
    int64_t econ_ret{0};
    int64_t cons_ret{0};
    int64_t raw_short{0};
    int64_t raw_med{0};
    int64_t raw_long{0};
    int64_t dep_fee{0};
    int64_t rs_pass_mem{0};
    int64_t rs_fail_mem{0};
    int64_t rm_pass_mem{0};
    int64_t rm_fail_mem{0};
    int64_t rl_pass_mem{0};
    int64_t rl_fail_mem{0};
    int64_t smart_pass_start{-1};
    int64_t smart_pass_end{-1};
    int64_t smart_fail_start{-1};
    int64_t smart_fail_end{-1};
    int64_t smart_t2{0};
    int64_t smart_t3{0};
    int64_t max_usable{0};
    int64_t max_target{0};
    FeeRateObs fr_econ;
    FeeRateObs fr_cons;
};

struct StepObs {
    QueryObs q;
    bool has_ret{false};
    bool ret{false};
};

struct Session {
    fs::path est_path;
    std::unique_ptr<CBlockPolicyEstimator> est;
    std::map<int64_t, TxRec> submitted;
    uint64_t seq{1};
};

VarIdx g_v;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    SelectBaseParams(ChainType::MAIN);
    init_model();
    g_v.nBestSeenHeight = var_index("nBestSeenHeight");
    g_v.firstRecordedHeight = var_index("firstRecordedHeight");
    g_v.historicalFirst = var_index("historicalFirst");
    g_v.historicalBest = var_index("historicalBest");
    g_v.mapMemPoolTxs = var_index("mapMemPoolTxs");
    g_v.shortStats = var_index("shortStats");
    g_v.medStats = var_index("medStats");
    g_v.longStats = var_index("longStats");
    g_v.trackedTxs = var_index("trackedTxs");
    g_v.untrackedTxs = var_index("untrackedTxs");
    g_v.disk = var_index("disk");
    g_v.lastQuery = var_index("lastQuery");
    g_v.lastAct = var_index("lastAct");
}

FileSpec build_preset(const std::string& kind)
{
    FileSpec fs;
    fs.buckets = {100.0, 200.0, 500.0, 1e99};
    fs.shrt = make_zero_stats(4, 3, 1, 0.5);
    fs.med = make_zero_stats(4, 3, 2, 0.5);
    fs.lng = make_zero_stats(4, 3, 4, 0.5);
    if (kind == "empty") return fs;
    fs.best_seen = 10;
    fs.hist_first = 1;
    fs.hist_best = 10;
    if (kind == "fail_reason") return fs;
    if (kind == "cons_econ") {
        fs.shrt.tx_ct_avg[0] = 10.0;
        fs.shrt.tx_ct_avg[2] = 2.0;
        fs.shrt.feerate_avg[0] = 1000.0;
        fs.shrt.feerate_avg[2] = 1000.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.shrt.conf_avg[p][0] = 9.0;
            fs.shrt.conf_avg[p][2] = 2.0;
        }
        fs.med.tx_ct_avg[0] = 10.0;
        fs.med.tx_ct_avg[2] = 2.0;
        fs.med.feerate_avg[0] = 1000.0;
        fs.med.feerate_avg[2] = 1000.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.med.conf_avg[p][0] = 9.0;
            fs.med.conf_avg[p][2] = 1.0;
        }
        fs.lng.tx_ct_avg[0] = 10.0;
        fs.lng.tx_ct_avg[2] = 2.0;
        fs.lng.feerate_avg[0] = 1000.0;
        fs.lng.feerate_avg[2] = 1000.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.lng.conf_avg[p][0] = 9.0;
            fs.lng.conf_avg[p][2] = 1.0;
        }
        return fs;
    }
    if (kind == "monotone") {
        fs.shrt.tx_ct_avg[0] = 2.0;
        fs.shrt.tx_ct_avg[2] = 2.0;
        fs.shrt.feerate_avg[0] = 200.0;
        fs.shrt.feerate_avg[2] = 1000.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.shrt.conf_avg[p][0] = 2.0;
            fs.shrt.conf_avg[p][2] = 2.0;
        }
        fs.med.tx_ct_avg[0] = 2.0;
        fs.med.tx_ct_avg[2] = 2.0;
        fs.med.feerate_avg[0] = 200.0;
        fs.med.feerate_avg[2] = 1000.0;
        fs.med.conf_avg[2][2] = 2.0;
        return fs;
    }
    if (kind == "combine") {
        fs.shrt.tx_ct_avg[0] = 0.5;
        fs.shrt.tx_ct_avg[1] = 0.5;
        fs.shrt.tx_ct_avg[2] = 0.5;
        fs.shrt.feerate_avg[0] = 50.0;
        fs.shrt.feerate_avg[1] = 100.0;
        fs.shrt.feerate_avg[2] = 250.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.shrt.conf_avg[p][1] = 0.5;
            fs.shrt.conf_avg[p][2] = 0.5;
        }
        return fs;
    }
    if (kind == "reasons") {
        for (int b = 0; b < 3; ++b) {
            double r = (b == 0) ? 100.0 : (b == 1 ? 200.0 : 500.0);
            fs.shrt.tx_ct_avg[b] = 4.0;
            fs.shrt.feerate_avg[b] = 4.0 * r;
            fs.med.tx_ct_avg[b] = 4.0;
            fs.med.feerate_avg[b] = 4.0 * r;
        }
        for (size_t p = 0; p < 3; ++p) {
            fs.shrt.conf_avg[p][2] = 4.0;
            fs.shrt.conf_avg[p][1] = (p >= 2) ? 4.0 : 3.0;
            fs.shrt.conf_avg[p][0] = (p >= 2) ? 4.0 : 2.0;
            fs.med.conf_avg[p][2] = 4.0;
            fs.med.conf_avg[p][1] = (p >= 1) ? 4.0 : 3.0;
            fs.med.conf_avg[p][0] = (p >= 2) ? 4.0 : 2.0;
        }
        fs.lng.tx_ct_avg[2] = 4.0;
        fs.lng.tx_ct_avg[3] = 4.0;
        fs.lng.feerate_avg[2] = 2000.0;
        fs.lng.feerate_avg[3] = 4000.0;
        for (size_t p = 0; p < 3; ++p) {
            fs.lng.conf_avg[p][2] = 2.0;
            fs.lng.conf_avg[p][3] = 4.0;
        }
        return fs;
    }
    std::abort();
}

CTransactionRef make_tx_1000(uint32_t id)
{
    CMutableTransaction mtx;
    CScript sig;
    for (int i = 0; i < 260; ++i) sig.push_back('X');
    mtx.vin.emplace_back(COutPoint{Txid{}, id}, sig);
    mtx.vout.emplace_back(0, CScript{});
    int64_t base_sz = GetVirtualTransactionSize(CTransaction{mtx});
    if (base_sz > 1000) std::abort();
    for (int64_t i = 0; i < 1000 - base_sz; ++i) sig.push_back('X');
    mtx.vin[0].scriptSig = sig;
    CTransactionRef ref = MakeTransactionRef(std::move(mtx));
    if (GetVirtualTransactionSize(*ref) != 1000) std::abort();
    return ref;
}

const CTransactionRef& tx_for(int64_t tid)
{
    static std::map<int64_t, CTransactionRef> cache;
    auto it = cache.find(tid);
    if (it == cache.end()) it = cache.emplace(tid, make_tx_1000(static_cast<uint32_t>(tid))).first;
    return it->second;
}

std::string reason_tag(BlockPolicyEstimateReason r)
{
    const std::string s = StringForBlockPolicyEstimateReason(r);
    if (s == "None") return "NONE";
    if (s == "Half Target 60% Threshold") return "HALF_ESTIMATE";
    if (s == "Target 85% Threshold") return "FULL_ESTIMATE";
    if (s == "Double Target 95% Threshold") return "DOUBLE_ESTIMATE";
    if (s == "Conservative Double Target longer horizon") return "CONSERVATIVE";
    return "UNKNOWN:" + s;
}

int64_t bound_to_int(double v)
{
    if (std::isnan(v) || v < 0.0) return -1;
    if (std::isinf(v) || v > 1e50) return 1000000;
    return static_cast<int64_t>(std::llround(v));
}

FeeRateObs fee_rate_obs(const util::Expected<FeeRateEstimation, FeeRateEstimationError>& r)
{
    const FeeRateEstimation& e = FeeRateEstimationRef(r);
    FeeRateObs o;
    o.ok = r.has_value();
    o.num = e.feerate.fee;
    o.den = e.feerate.size;
    o.tgt = e.returned_target;
    o.type = std::string(FeeRateEstimatorTypeToString(e.feerate_estimator));
    return o;
}

bool cmp_vec_fp(tlac_v mvec, const std::vector<double>& cvec, const char* tag, bool abort_on_fail)
{
    if (tlac_v_len(mvec) != cvec.size()) {
        return mismatch(abort_on_fail, "mismatch %s size: model=%zu core=%zu", tag, tlac_v_len(mvec), cvec.size());
    }
    for (size_t b = 0; b < cvec.size(); ++b) {
        int64_t mval = fcn_int_at(mvec, static_cast<int64_t>(b + 1));
        int64_t cval = static_cast<int64_t>(std::llround(cvec[b] * 64.0));
        if (mval != cval) {
            return mismatch(abort_on_fail, "mismatch %s[%zu]: model=%lld core=%lld",
                            tag, b, static_cast<long long>(mval), static_cast<long long>(cval));
        }
    }
    return true;
}

bool cmp_mat_fp(tlac_v mmat, const std::vector<std::vector<double>>& cmat, const char* tag, bool abort_on_fail)
{
    if (tlac_v_len(mmat) != cmat.size()) {
        return mismatch(abort_on_fail, "mismatch %s periods: model=%zu core=%zu", tag, tlac_v_len(mmat), cmat.size());
    }
    for (size_t p = 0; p < cmat.size(); ++p) {
        if (!cmp_vec_fp(fcn_get_int(mmat, static_cast<int64_t>(p + 1)), cmat[p], tag, abort_on_fail)) return false;
    }
    return true;
}

bool cmp_stats(tlac_v mst, const StatsSpec& cst, const char* tag, bool abort_on_fail)
{
    const int64_t dnum = rec_int(mst, "decayNum");
    const int64_t dden = rec_int(mst, "decayDen");
    if (cst.decay != static_cast<double>(dnum) / static_cast<double>(dden) ||
        static_cast<int64_t>(cst.scale) != rec_int(mst, "scale") ||
        static_cast<int64_t>(cst.conf_avg.size()) != rec_int(mst, "maxPeriods") ||
        static_cast<int64_t>(cst.tx_ct_avg.size()) != rec_int(mst, "nb")) {
        return mismatch(abort_on_fail, "mismatch %s shape: decay=%lld/%lld vs %g scale=%lld/%u periods=%lld/%zu nb=%lld/%zu",
                        tag, static_cast<long long>(dnum), static_cast<long long>(dden), cst.decay,
                        static_cast<long long>(rec_int(mst, "scale")), cst.scale,
                        static_cast<long long>(rec_int(mst, "maxPeriods")), cst.conf_avg.size(),
                        static_cast<long long>(rec_int(mst, "nb")), cst.tx_ct_avg.size());
    }
    if (!cmp_vec_fp(rec_get(mst, "txCtAvg"), cst.tx_ct_avg, tag, abort_on_fail)) return false;
    if (!cmp_vec_fp(rec_get(mst, "feerateAvg"), cst.feerate_avg, tag, abort_on_fail)) return false;
    if (!cmp_mat_fp(rec_get(mst, "confAvg"), cst.conf_avg, tag, abort_on_fail)) return false;
    if (!cmp_mat_fp(rec_get(mst, "failAvg"), cst.fail_avg, tag, abort_on_fail)) return false;
    return true;
}

bool cmp_default_buckets(const std::vector<double>& cb, const char* tag, bool abort_on_fail)
{
    static constexpr std::array<int64_t, 4> kDefaultBuckets{100, 200, 500, 1000000};
    if (cb.size() != kDefaultBuckets.size()) {
        return mismatch(abort_on_fail, "mismatch %s buckets size: model=%zu core=%zu", tag, kDefaultBuckets.size(), cb.size());
    }
    for (size_t i = 0; i < cb.size(); ++i) {
        if (kDefaultBuckets[i] != bound_to_int(cb[i])) {
            return mismatch(abort_on_fail, "mismatch %s bucket[%zu]", tag, i);
        }
    }
    return true;
}

FileSpec parse_file_spec(std::span<const std::byte> raw)
{
    SpanReader sr{raw};
    FileSpec snap;
    sr >> snap.version;
    sr >> snap.best_seen;
    sr >> snap.hist_first;
    sr >> snap.hist_best;
    sr >> Using<VectorFormatter<EncDoubleFmt>>(snap.buckets);
    read_stats_spec(sr, snap.med);
    read_stats_spec(sr, snap.shrt);
    read_stats_spec(sr, snap.lng);
    if (!sr.empty()) std::abort();
    return snap;
}

bool cmp_file(tlac_v mver, tlac_v mbest, tlac_v mfirst, tlac_v mhbest, tlac_v mshort, tlac_v mmed, tlac_v mlong,
              const FileSpec& f, const char* tag, bool abort_on_fail)
{
    if (as_int(mver) != static_cast<int64_t>(f.version) ||
        as_int(mbest) != static_cast<int64_t>(f.best_seen) ||
        as_int(mfirst) != static_cast<int64_t>(f.hist_first) ||
        as_int(mhbest) != static_cast<int64_t>(f.hist_best)) {
        return mismatch(abort_on_fail, "mismatch %s header: ver=%d best=%lld/%u first=%lld/%u hbest=%lld/%u",
                        tag, f.version, static_cast<long long>(as_int(mbest)), f.best_seen,
                        static_cast<long long>(as_int(mfirst)), f.hist_first,
                        static_cast<long long>(as_int(mhbest)), f.hist_best);
    }
    if (!cmp_default_buckets(f.buckets, tag, abort_on_fail)) return false;
    if (!cmp_stats(mshort, f.shrt, tag, abort_on_fail)) return false;
    if (!cmp_stats(mmed, f.med, tag, abort_on_fail)) return false;
    if (!cmp_stats(mlong, f.lng, tag, abort_on_fail)) return false;
    return true;
}

void reset_session(Session& s)
{
    fs::path td = fs::PathFromString(init_pid_tmp("feeest_tlac"));
    s.est_path = td / "block_policy_estimates.dat";
    std::error_code ec;
    fs::remove(s.est_path, ec);
    FileSpec init_spec = build_preset(FEE_PRESET);
    if (!write_file_spec(s.est_path, init_spec)) std::abort();
    s.est = std::make_unique<CBlockPolicyEstimator>(s.est_path, false);
    fs::remove(s.est_path, ec);
    s.submitted.clear();
    s.seq = 1;
}

bool cmp_fr(tlac_v m, const FeeRateObs& o)
{
    return rec_bool(m, "ok") == o.ok && rec_int(m, "num") == o.num && rec_int(m, "den") == o.den &&
           rec_int(m, "tgt") == o.tgt && o.type == "block_policy";
}

bool check_query(const QueryObs& q, bool abort_on_fail)
{
    if (!q.valid) return true;
    tlac_v mq = cur_var(g_v.lastQuery);
    bool ok =
        rec_bool(mq, "valid") &&
        rec_int(mq, "econFee") == q.econ_fee &&
        rec_int(mq, "consFee") == q.cons_fee &&
        q.econ_reason == rec_str(mq, "econReason") &&
        q.cons_reason == rec_str(mq, "consReason") &&
        rec_int(mq, "econRet") == q.econ_ret &&
        rec_int(mq, "consRet") == q.cons_ret &&
        rec_int(mq, "rawShort") == q.raw_short &&
        rec_int(mq, "rawMed") == q.raw_med &&
        rec_int(mq, "rawLong") == q.raw_long &&
        rec_int(mq, "depFee") == q.dep_fee &&
        rec_int(mq, "rShortPassMem") == q.rs_pass_mem &&
        rec_int(mq, "rShortFailMem") == q.rs_fail_mem &&
        rec_int(mq, "rMedPassMem") == q.rm_pass_mem &&
        rec_int(mq, "rMedFailMem") == q.rm_fail_mem &&
        rec_int(mq, "rLongPassMem") == q.rl_pass_mem &&
        rec_int(mq, "rLongFailMem") == q.rl_fail_mem &&
        rec_int(mq, "smartPassStart") == q.smart_pass_start &&
        rec_int(mq, "smartPassEnd") == q.smart_pass_end &&
        rec_int(mq, "smartFailStart") == q.smart_fail_start &&
        rec_int(mq, "smartFailEnd") == q.smart_fail_end &&
        rec_int(mq, "smartT2") == q.smart_t2 &&
        rec_int(mq, "smartT3") == q.smart_t3 &&
        rec_int(mq, "maxU") == q.max_usable &&
        rec_int(mq, "maxTarget") == q.max_target &&
        cmp_fr(rec_get(mq, "frEcon"), q.fr_econ) &&
        cmp_fr(rec_get(mq, "frCons"), q.fr_cons);
    if (!ok) {
        return mismatch(abort_on_fail, "query mismatch: econ=%lld/%lld cons=%lld/%lld reason=%s/%s %s/%s maxU=%lld/%lld",
                        static_cast<long long>(rec_int(mq, "econFee")), static_cast<long long>(q.econ_fee),
                        static_cast<long long>(rec_int(mq, "consFee")), static_cast<long long>(q.cons_fee),
                        rec_str(mq, "econReason").c_str(), q.econ_reason.c_str(),
                        rec_str(mq, "consReason").c_str(), q.cons_reason.c_str(),
                        static_cast<long long>(rec_int(mq, "maxU")), static_cast<long long>(q.max_usable));
    }
    return true;
}

bool check_state(const Session& s, const StepObs& o, bool abort_on_fail)
{
    if (!check_query(o.q, abort_on_fail)) return false;
    if (o.has_ret && rec_bool(cur_var(g_v.lastAct), "ret") != o.ret) {
        return mismatch(abort_on_fail, "removeTx return mismatch: model=%d core=%d",
                        rec_bool(cur_var(g_v.lastAct), "ret") ? 1 : 0, o.ret ? 1 : 0);
    }

    unsigned int best_seen = 0;
    unsigned int first_rec = 0;
    unsigned int hist_first = 0;
    unsigned int hist_best = 0;
    unsigned int tracked = 0;
    unsigned int untracked = 0;
    std::map<Txid, std::pair<unsigned int, unsigned int>> core_mp;
    {
        LOCK(s.est->m_cs_fee_estimator);
        best_seen = s.est->nBestSeenHeight;
        first_rec = s.est->firstRecordedHeight;
        hist_first = s.est->historicalFirst;
        hist_best = s.est->historicalBest;
        tracked = s.est->trackedTxs;
        untracked = s.est->untrackedTxs;
        for (const auto& [h, info] : s.est->mapMemPoolTxs) core_mp.emplace(h, std::make_pair(info.blockHeight, info.bucketIndex));
    }
    bool disk_present = fs::exists(s.est_path);
    tlac_v mdisk = cur_var(g_v.disk);

    if (as_int(cur_var(g_v.nBestSeenHeight)) != static_cast<int64_t>(best_seen) ||
        as_int(cur_var(g_v.firstRecordedHeight)) != static_cast<int64_t>(first_rec) ||
        as_int(cur_var(g_v.historicalFirst)) != static_cast<int64_t>(hist_first) ||
        as_int(cur_var(g_v.historicalBest)) != static_cast<int64_t>(hist_best) ||
        tlac_v_len(cur_var(g_v.mapMemPoolTxs)) != core_mp.size() ||
        as_int(cur_var(g_v.trackedTxs)) != static_cast<int64_t>(tracked) ||
        as_int(cur_var(g_v.untrackedTxs)) != static_cast<int64_t>(untracked) ||
        rec_bool(mdisk, "present") != disk_present) {
        return mismatch(abort_on_fail, "scalar mismatch: best=%lld/%u first=%lld/%u hf=%lld/%u hb=%lld/%u mp=%zu/%zu tr=%lld/%u untr=%lld/%u disk=%d/%d",
                        static_cast<long long>(as_int(cur_var(g_v.nBestSeenHeight))), best_seen,
                        static_cast<long long>(as_int(cur_var(g_v.firstRecordedHeight))), first_rec,
                        static_cast<long long>(as_int(cur_var(g_v.historicalFirst))), hist_first,
                        static_cast<long long>(as_int(cur_var(g_v.historicalBest))), hist_best,
                        tlac_v_len(cur_var(g_v.mapMemPoolTxs)), core_mp.size(),
                        static_cast<long long>(as_int(cur_var(g_v.trackedTxs))), tracked,
                        static_cast<long long>(as_int(cur_var(g_v.untrackedTxs))), untracked,
                        rec_bool(mdisk, "present") ? 1 : 0, disk_present ? 1 : 0);
    }

    tlac_v mmp = cur_var(g_v.mapMemPoolTxs);
    for (size_t i = 0, n = tlac_v_len(mmp); i < n; ++i) {
        int64_t tid = as_int(tlac_v_fcn_key(mmp, i));
        tlac_v info = tlac_v_fcn_val(mmp, i);
        auto it = core_mp.find(tx_for(tid)->GetHash());
        if (it == core_mp.end() ||
            static_cast<int64_t>(it->second.first) != rec_int(info, "height") ||
            static_cast<int64_t>(it->second.second) != rec_int(info, "bucket") - 1) {
            return mismatch(abort_on_fail, "mapMemPoolTxs mismatch for tx %lld", static_cast<long long>(tid));
        }
    }

    MallocGuard mg;
    size_t raw_sz = 0;
    FILE* mf = open_memstream(&mg.ptr, &raw_sz);
    if (!mf) std::abort();
    AutoFile af{mf};
    if (!s.est->Write(af)) std::abort();
    if (af.fclose() != 0) std::abort();
    FileSpec snap = parse_file_spec(std::as_bytes(std::span{mg.ptr, raw_sz}));

    if (static_cast<int64_t>(snap.best_seen) != static_cast<int64_t>(best_seen)) std::abort();
    if (!cmp_default_buckets(snap.buckets, "live", abort_on_fail)) return false;
    if (!cmp_stats(cur_var(g_v.shortStats), snap.shrt, "short", abort_on_fail)) return false;
    if (!cmp_stats(cur_var(g_v.medStats), snap.med, "med", abort_on_fail)) return false;
    if (!cmp_stats(cur_var(g_v.longStats), snap.lng, "long", abort_on_fail)) return false;

    if (disk_present) {
        std::ifstream in(fs::PathToString(s.est_path), std::ios::binary);
        std::vector<char> bytes((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
        FileSpec df = parse_file_spec(std::as_bytes(std::span{bytes}));
        if (!cmp_file(rec_get(mdisk, "version"), rec_get(mdisk, "bestSeen"), rec_get(mdisk, "histFirst"), rec_get(mdisk, "histBest"),
                      rec_get(mdisk, "short"), rec_get(mdisk, "med"), rec_get(mdisk, "long"), df, "disk", abort_on_fail)) {
            return false;
        }
    }
    return true;
}

TxRec rec_for_block(const Session& s, int64_t tid, unsigned int best)
{
    auto it = s.submitted.find(tid);
    if (it != s.submitted.end()) return it->second;
    return TxRec{tx_for(tid), 100, best};
}

bool apply_action(Session& s, const char* act, StepObs& o)
{
    o = StepObs{};
    tlac_v la = cur_var(g_v.lastAct);
    const std::string op = rec_str(la, "op");

    if (std::strcmp(act, "ActProcessTx") == 0) {
        if (op != "tx") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        const int64_t tid = rec_int(la, "tid");
        const unsigned int h = static_cast<unsigned int>(rec_int(la, "h"));
        const CAmount fee = rec_int(la, "fee");
        const std::string why = rec_str(la, "why");
        if (why != "ok" && why != "bypass" && why != "package" && why != "notcurrent" && why != "parents") {
            return mismatch(false, "unknown tx flag %s", why.c_str());
        }
        const CTransactionRef& tx = tx_for(tid);
        NewMempoolTransactionInfo info(tx, fee, GetVirtualTransactionSize(*tx), h,
                                       why == "bypass", why == "package", why != "notcurrent", why != "parents");
        s.est->processTransaction(info);
        s.submitted[tid] = TxRec{tx, fee, h};
    } else if (std::strcmp(act, "ActRemoveTx") == 0) {
        if (op != "remove") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        o.has_ret = true;
        o.ret = s.est->removeTx(tx_for(rec_int(la, "tid"))->GetHash());
    } else if (std::strcmp(act, "ActProcessBlock") == 0) {
        if (op != "block") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        const unsigned int h = static_cast<unsigned int>(rec_int(la, "h"));
        unsigned int best = 0;
        {
            LOCK(s.est->m_cs_fee_estimator);
            best = s.est->nBestSeenHeight;
        }
        std::vector<RemovedMempoolTransactionInfo> removed;
        for (int64_t tid : to_int_set(rec_get(la, "txs"))) {
            TxRec r = rec_for_block(s, tid, best);
            CTxMemPoolEntry entry(r.tx, r.fee, 0, r.height, s.seq++, false, 0, LockPoints{});
            removed.emplace_back(entry);
        }
        s.est->processBlock(removed, h);
    } else if (std::strcmp(act, "ActFlushUnconfirmed") == 0) {
        if (op != "flush") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        s.est->FlushUnconfirmed();
    } else if (std::strcmp(act, "ActWriteDisk") == 0) {
        if (op != "write") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        s.est->FlushFeeEstimates();
    } else if (std::strcmp(act, "ActFlushAll") == 0) {
        if (op != "flushall") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        s.est->Flush();
    } else if (std::strcmp(act, "ActReloadFresh") == 0) {
        if (op != "reload") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        s.est = std::make_unique<CBlockPolicyEstimator>(s.est_path, false);
    } else if (std::strcmp(act, "ActQueryEstimates") == 0) {
        if (op != "init" && op != "query") return mismatch(false, "lastAct op %s for %s", op.c_str(), act);
        int tgt = static_cast<int>(op == "query" ? rec_int(la, "h") : rec_int(cur_var(g_v.lastQuery), "target"));
        QueryObs& q = o.q;
        FeeCalculation econ_calc;
        FeeCalculation cons_calc;
        CFeeRate econ = s.est->estimateSmartFee(tgt, &econ_calc, false);
        CFeeRate cons = s.est->estimateSmartFee(tgt, &cons_calc, true);
        EstimationResult rs_res, rm_res, rl_res;
        CFeeRate r_short = s.est->estimateRawFee(tgt, 0.85, FeeEstimateHorizon::SHORT_HALFLIFE, &rs_res);
        CFeeRate r_med = s.est->estimateRawFee(tgt, 0.85, FeeEstimateHorizon::MED_HALFLIFE, &rm_res);
        CFeeRate r_long = s.est->estimateRawFee(tgt, 0.85, FeeEstimateHorizon::LONG_HALFLIFE, &rl_res);
        CFeeRate dep = s.est->estimateFee(tgt);
        FeeCalculation t2_calc, t3_calc;
        CFeeRate t2_cons = s.est->estimateSmartFee(2, &t2_calc, true);
        CFeeRate t3_cons = s.est->estimateSmartFee(3, &t3_calc, true);
        q.valid = true;
        q.econ_fee = econ.GetFeePerK();
        q.cons_fee = cons.GetFeePerK();
        q.econ_reason = reason_tag(econ_calc.reason);
        q.cons_reason = reason_tag(cons_calc.reason);
        q.econ_ret = econ_calc.returnedTarget;
        q.cons_ret = cons_calc.returnedTarget;
        q.raw_short = r_short.GetFeePerK();
        q.raw_med = r_med.GetFeePerK();
        q.raw_long = r_long.GetFeePerK();
        q.dep_fee = dep.GetFeePerK();
        q.rs_pass_mem = static_cast<int64_t>(std::llround(rs_res.pass.inMempool));
        q.rs_fail_mem = static_cast<int64_t>(std::llround(rs_res.fail.inMempool));
        q.rm_pass_mem = static_cast<int64_t>(std::llround(rm_res.pass.inMempool));
        q.rm_fail_mem = static_cast<int64_t>(std::llround(rm_res.fail.inMempool));
        q.rl_pass_mem = static_cast<int64_t>(std::llround(rl_res.pass.inMempool));
        q.rl_fail_mem = static_cast<int64_t>(std::llround(rl_res.fail.inMempool));
        q.smart_pass_start = bound_to_int(econ_calc.est.pass.start);
        q.smart_pass_end = bound_to_int(econ_calc.est.pass.end);
        q.smart_fail_start = bound_to_int(econ_calc.est.fail.start);
        q.smart_fail_end = bound_to_int(econ_calc.est.fail.end);
        q.smart_t2 = t2_cons.GetFeePerK();
        q.smart_t3 = t3_cons.GetFeePerK();
        {
            LOCK(s.est->m_cs_fee_estimator);
            q.max_usable = s.est->MaxUsableEstimate();
        }
        q.max_target = s.est->MaximumTarget();
        q.fr_econ = fee_rate_obs(s.est->EstimateFeeRate(tgt, false));
        q.fr_cons = fee_rate_obs(s.est->EstimateFeeRate(tgt, true));
    } else {
        return false;
    }
    return true;
}

int run_bfs_mode()
{
    Session sess;
    auto on_reset = [&](size_t) -> bool {
        reset_session(sess);
        return check_state(sess, StepObs{}, false);
    };
    auto on_step = [&](const char* act, size_t) -> bool {
        StepObs o{};
        if (!apply_action(sess, act, o)) return mismatch(false, "unknown action: %s", act);
        return check_state(sess, o, false);
    };
    auto on_cleanup = [&]() {
        sess.est.reset();
        cleanup_pid_tmp();
    };
    return run_bfs(on_reset, on_step, on_cleanup);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    Session s;
    auto on_reset = [&](size_t) {
        reset_session(s);
        check_state(s, StepObs{}, true);
    };
    auto on_step = [&](const char* act, size_t) -> bool {
        StepObs o{};
        if (!apply_action(s, act, o)) mismatch(true, "unknown action: %s", act);
        check_state(s, o, true);
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
