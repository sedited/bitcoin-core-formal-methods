#include <consensus/amount.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <policy/feerate.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <uint256.h>
#include <util/translation.h>
#include <wallet/coinselection.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <vector>

const TranslateFn G_TRANSLATION_FUN{nullptr};

extern "C" {
lean_object* initialize_coinselection_Ffi(uint8_t builtin);
lean_object* lean_cs_bnb(lean_object* rec);
lean_object* lean_cs_coingrinder(lean_object* rec);
lean_object* lean_cs_waste(lean_object* rec);
lean_object* lean_cs_knapsack(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Rd;
using lean_fuzz::Wr;
using lean_fuzz::call;

int g_forced_mode = -1;
bool g_cal_no_bump_discount = false;
bool g_cal_bnb_zero_change_cost = false;
bool g_cal_cg_zero_change_target = false;
bool g_cal_knapsack_zero_change_target = false;

struct TieStats {
    uint64_t runs = 0;
    uint64_t tie_outcome = 0;
    uint64_t weight_tie = 0;
};
TieStats g_stats[4];
constexpr uint64_t kFloorWarmup = 1000;

void count_ties(int mode, uint8_t flags)
{
    TieStats& st = g_stats[mode];
    ++st.runs;
    if (flags & 1) ++st.tie_outcome;
    if (flags & 2) ++st.weight_tie;
}

void check_floor(int mode, const char* name, uint64_t min_outcome_pct, uint64_t min_weight_pct)
{
    const TieStats& st = g_stats[mode];
    if (st.runs % 1000 != 0) return;
    std::fprintf(stderr, "coinselection_fuzz_lean: %s runs=%llu tie_outcome=%llu weight_tie=%llu\n", name,
                 static_cast<unsigned long long>(st.runs), static_cast<unsigned long long>(st.tie_outcome),
                 static_cast<unsigned long long>(st.weight_tie));
    if (st.runs < kFloorWarmup) return;
    if (st.tie_outcome * 1000 < st.runs * min_outcome_pct || st.weight_tie * 100 < st.runs * min_weight_pct) {
        std::fprintf(stderr, "COVERAGE FLOOR %s\n", name);
        std::abort();
    }
}

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_coinselection_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"bnb", "coingrinder", "waste", "knapsack"});
        g_cal_no_bump_discount = lean_fuzz::cal_eq("no_bump_discount");
        g_cal_bnb_zero_change_cost = lean_fuzz::cal_eq("bnb_zero_change_cost");
        g_cal_cg_zero_change_target = lean_fuzz::cal_eq("cg_zero_change_target");
        g_cal_knapsack_zero_change_target = lean_fuzz::cal_eq("knapsack_zero_change_target");
    });
}

struct LeanRes {
    uint8_t status;
    int64_t selectedAmount;
    int64_t selectedValue;
    int64_t selectedEffectiveValue;
    int32_t selectedWeight;
    uint32_t selectedInputCount;
    int64_t inputWaste;
    int64_t totalWaste;
    bool algoCompleted;
    uint64_t selectionsEvaluated;
    uint8_t tieFlags;
};

LeanRes decode_res(const Bytes& b)
{
    Rd r{b.data(), b.size(), 0};
    LeanRes out{};
    out.status = r.u8();
    out.selectedAmount = r.i64();
    out.selectedValue = r.i64();
    out.selectedEffectiveValue = r.i64();
    out.selectedWeight = r.i32();
    out.selectedInputCount = r.u32();
    out.inputWaste = r.i64();
    out.totalWaste = r.i64();
    out.algoCompleted = r.bl();
    out.selectionsEvaluated = r.u64();
    out.tieFlags = r.u8();
    if (r.o != b.size()) std::abort();
    return out;
}

uint256 make_txid_bytes(uint64_t id)
{
    uint256 u;
    for (int i = 0; i < 8; ++i) u.data()[i] = static_cast<uint8_t>((id >> (8 * i)) & 0xff);
    return u;
}

wallet::OutputGroup clone_group(uint64_t id, const wallet::OutputGroup& prev, CFeeRate lt_rate, bool sffo)
{
    wallet::OutputGroup g;
    g.m_long_term_feerate = lt_rate;
    g.m_subtract_fee_outputs = sffo;
    uint32_t vout = 0;
    for (const auto& c : prev.m_outputs) {
        COutPoint op{Txid::FromUint256(make_txid_bytes(id)), vout++};
        auto coin = std::make_shared<wallet::COutput>(op, c->txout, c->depth, c->input_bytes, true, true, 0, true, c->GetFee());
        g.Insert(coin, 0, 0);
    }
    return g;
}

void write_pool(Wr& w, const std::vector<wallet::OutputGroup>& pool)
{
    w.u32(static_cast<uint32_t>(pool.size()));
    for (const auto& g : pool) {
        w.i64(g.m_value);
        w.i64(g.effective_value);
        w.i64(g.fee);
        w.i64(g.long_term_fee);
        w.i32(g.m_weight);
        w.bl(g.m_subtract_fee_outputs);
        w.u32(static_cast<uint32_t>(g.m_outputs.size()));
    }
}

uint8_t core_err_status(const util::Result<wallet::SelectionResult>& res)
{
    if (res) return 0;
    return util::ErrorString(res).original.empty() ? 1 : 2;
}

CAmount core_input_waste(const wallet::SelectionResult& res)
{
    CAmount w = 0;
    for (const auto& coin : res.GetInputSet()) {
        w += coin->GetFee() - coin->long_term_fee;
    }
    return w;
}

void check_err_fields(const char* name, const LeanRes& lr)
{
    if (lr.selectedAmount != 0 || lr.selectedValue != 0 || lr.selectedEffectiveValue != 0 ||
        lr.selectedWeight != 0 || lr.selectedInputCount != 0 || lr.inputWaste != 0 || lr.totalWaste != 0) {
        std::fprintf(stderr, "%s error fields MISMATCH: amt=%lld val=%lld eff=%lld wt=%d cnt=%u inw=%lld totw=%lld\n",
            name, static_cast<long long>(lr.selectedAmount), static_cast<long long>(lr.selectedValue),
            static_cast<long long>(lr.selectedEffectiveValue), lr.selectedWeight, lr.selectedInputCount,
            static_cast<long long>(lr.inputWaste), static_cast<long long>(lr.totalWaste));
        std::abort();
    }
}

std::vector<wallet::OutputGroup> gen_pool(FuzzIn& in, uint64_t id_base)
{
    size_t count = 1 + (in.u8() % 64);
    bool sffo = (in.u8() & 1) != 0;
    uint8_t rate_mode = in.u8() % 4;
    CAmount eff_sat_per_kb = 0;
    CAmount lt_sat_per_kb = 0;
    if (rate_mode == 0) {
        eff_sat_per_kb = 1000 + static_cast<CAmount>(in.u32() % 50000);
        lt_sat_per_kb = 1000 + static_cast<CAmount>(in.u32() % 10000);
    } else if (rate_mode == 1) {
        eff_sat_per_kb = 1000 + static_cast<CAmount>(in.u32() % 10000);
        lt_sat_per_kb = 10000 + static_cast<CAmount>(in.u32() % 50000);
    } else if (rate_mode == 2) {
        eff_sat_per_kb = 5000;
        lt_sat_per_kb = 5000;
    } else {
        eff_sat_per_kb = static_cast<CAmount>(in.u32() % 30000);
        lt_sat_per_kb = static_cast<CAmount>(in.u32() % 30000);
    }
    CFeeRate eff_rate{eff_sat_per_kb};
    CFeeRate lt_rate{lt_sat_per_kb};
    uint8_t val_scale = in.u8() % 3;

    std::vector<wallet::OutputGroup> pool;
    pool.reserve(count);
    for (size_t i = 0; i < count; ++i) {
        uint8_t clone_flag = in.u8();
        if (!pool.empty() && (clone_flag % 6) == 0) {
            const auto& prev = pool[clone_flag % pool.size()];
            pool.push_back(clone_group(id_base + i, prev, lt_rate, sffo));
            continue;
        }
        if (!pool.empty() && (clone_flag % 6) == 1) {
            const auto& prev = pool[clone_flag % pool.size()];
            CAmount prev_amt = prev.GetSelectionAmount();
            CAmount prev_waste = prev.fee - prev.long_term_fee;
            int ib1 = 41 + static_cast<int>(in.u8() % 180);
            int ib2 = 41 + static_cast<int>(in.u8() % 180);
            if ((ib1 + ib2) * WITNESS_SCALE_FACTOR == prev.m_weight) ib2 += 1;
            CAmount lt1 = lt_rate.GetFee(ib1);
            CAmount lt2 = lt_rate.GetFee(ib2);
            CAmount tot_fee = lt1 + lt2 + prev_waste;
            if (prev_amt >= 2 && tot_fee >= 0) {
                CAmount f1 = tot_fee / 2;
                CAmount f2 = tot_fee - f1;
                CAmount a1 = prev_amt / 2;
                CAmount a2 = prev_amt - a1;
                CAmount v1 = sffo ? a1 : (a1 + f1);
                CAmount v2 = sffo ? a2 : (a2 + f2);
                wallet::OutputGroup g;
                g.m_long_term_feerate = lt_rate;
                g.m_subtract_fee_outputs = sffo;
                COutPoint op1{Txid::FromUint256(make_txid_bytes(id_base + i)), 0};
                COutPoint op2{Txid::FromUint256(make_txid_bytes(id_base + i)), 1};
                g.Insert(std::make_shared<wallet::COutput>(op1, CTxOut{v1, CScript()}, 6, ib1, true, true, 0, true, f1), 0, 0);
                g.Insert(std::make_shared<wallet::COutput>(op2, CTxOut{v2, CScript()}, 6, ib2, true, true, 0, true, f2), 0, 0);
                pool.push_back(std::move(g));
                continue;
            }
        }
        size_t n_outs = ((clone_flag & 0x30) == 0x30) ? (2 + ((clone_flag >> 6) % 3)) : 1;
        wallet::OutputGroup g;
        g.m_long_term_feerate = lt_rate;
        g.m_subtract_fee_outputs = sffo;
        for (size_t j = 0; j < n_outs; ++j) {
            int ibytes = 41 + static_cast<int>(in.u8() % 200);
            CAmount fee = eff_rate.GetFee(ibytes);
            CAmount bump = (in.u8() % 4 == 0) ? static_cast<CAmount>(in.u32() % 5000) : 0;
            CAmount total_fee = fee + bump;
            CAmount eff_val = 0;
            if (val_scale == 0) {
                eff_val = 1 + static_cast<CAmount>(in.u8() % (40 / n_outs));
            } else if (val_scale == 1) {
                eff_val = 1 + static_cast<CAmount>(in.u32() % 500000);
            } else {
                eff_val = 1 + static_cast<CAmount>(in.u64() % 10000000000ULL);
            }
            CAmount val = sffo ? eff_val : (eff_val + total_fee);
            COutPoint op{Txid::FromUint256(make_txid_bytes(id_base + i)), static_cast<uint32_t>(j)};
            CTxOut txout{val, CScript()};
            auto coin = std::make_shared<wallet::COutput>(op, txout, 6, ibytes, true, true, 0, true, total_fee);
            g.Insert(coin, 0, 0);
        }
        pool.push_back(std::move(g));
    }
    return pool;
}

void fuzz_bnb(FuzzIn& in)
{
    auto pool = gen_pool(in, 1000);
    CAmount total_avail = 0;
    for (const auto& g : pool) total_avail += g.GetSelectionAmount();

    uint8_t tmode = in.u8() % 4;
    CAmount target = 1;
    if (tmode == 0) {
        target = 1 + static_cast<CAmount>(in.u64() % static_cast<uint64_t>(std::max<CAmount>(1, total_avail)));
    } else if (tmode == 1) {
        target = total_avail + 1 + static_cast<CAmount>(in.u32() % 1000);
    } else if (tmode == 2) {
        CAmount sub = 0;
        for (size_t i = 0; i < pool.size(); ++i) {
            if ((in.u8() & 1) != 0) sub += pool[i].GetSelectionAmount();
        }
        target = std::max<CAmount>(1, sub);
    } else {
        target = 1 + static_cast<CAmount>(in.u32() % 100000);
    }
    CAmount not_input_fees = static_cast<CAmount>(in.u32() % 10000);
    CAmount selection_target = target + not_input_fees;
    CAmount cost_of_change = static_cast<CAmount>(in.u32() % 50000);
    int max_weight = static_cast<int>(in.u32() % 200000);
    if ((in.u8() & 3) == 0) max_weight = 400000;

    Wr rec;
    rec.i64(selection_target);
    rec.i64(cost_of_change);
    rec.i32(max_weight);
    write_pool(rec, pool);

    Bytes lean_raw = call(lean_cs_bnb, rec);
    LeanRes lr = decode_res(lean_raw);

    auto core_pool = pool;
    CAmount core_cost_of_change = g_cal_bnb_zero_change_cost ? CAmount{0} : cost_of_change;
    auto core_res = wallet::SelectCoinsBnB(core_pool, selection_target, core_cost_of_change, max_weight);
    uint8_t core_st = core_err_status(core_res);
    count_ties(0, lr.tieFlags);

    if (core_st != lr.status) {
        std::fprintf(stderr, "BNB status mismatch: core=%u lean=%u\n", core_st, lr.status);
        std::abort();
    }
    if (core_res) {
        const bool sffo = pool[0].m_subtract_fee_outputs;
        CAmount core_amt = sffo ? core_res->GetSelectedValue() : core_res->GetSelectedEffectiveValue();
        CAmount core_in_waste = core_input_waste(*core_res);
        core_res->RecalculateWaste(MAX_MONEY, core_cost_of_change, 0);
        CAmount core_waste = core_res->GetWaste();
        if (core_amt != lr.selectedAmount ||
            core_res->GetSelectedValue() != lr.selectedValue ||
            core_res->GetSelectedEffectiveValue() != lr.selectedEffectiveValue ||
            core_res->GetWeight() != lr.selectedWeight ||
            core_res->GetInputSet().size() != lr.selectedInputCount ||
            core_in_waste != lr.inputWaste ||
            core_waste != lr.totalWaste ||
            core_res->GetAlgoCompleted() != lr.algoCompleted ||
            core_res->GetSelectionsEvaluated() != lr.selectionsEvaluated) {
            std::fprintf(stderr,
                "BNB result MISMATCH: amt=(%lld,%lld) val=(%lld,%lld) eff=(%lld,%lld) wt=(%d,%d) cnt=(%zu,%u) inw=(%lld,%lld) waste=(%lld,%lld) comp=(%d,%d) evals=(%zu,%llu)\n",
                static_cast<long long>(core_amt), static_cast<long long>(lr.selectedAmount),
                static_cast<long long>(core_res->GetSelectedValue()), static_cast<long long>(lr.selectedValue),
                static_cast<long long>(core_res->GetSelectedEffectiveValue()), static_cast<long long>(lr.selectedEffectiveValue),
                core_res->GetWeight(), lr.selectedWeight,
                core_res->GetInputSet().size(), lr.selectedInputCount,
                static_cast<long long>(core_in_waste), static_cast<long long>(lr.inputWaste),
                static_cast<long long>(core_waste), static_cast<long long>(lr.totalWaste),
                core_res->GetAlgoCompleted(), lr.algoCompleted,
                core_res->GetSelectionsEvaluated(), static_cast<unsigned long long>(lr.selectionsEvaluated));
            std::abort();
        }
    } else {
        check_err_fields("BNB", lr);
    }
}

void fuzz_coingrinder(FuzzIn& in)
{
    auto pool = gen_pool(in, 20000);
    CAmount total_avail = 0;
    for (const auto& g : pool) total_avail += g.GetSelectionAmount();

    uint8_t tmode = in.u8() % 3;
    CAmount selection_target = 1;
    CAmount change_target = static_cast<CAmount>(in.u32() % 100000);
    if (tmode == 0) {
        CAmount cap = std::max<CAmount>(1, total_avail);
        selection_target = 1 + static_cast<CAmount>(in.u64() % static_cast<uint64_t>(cap));
        change_target = static_cast<CAmount>(in.u32() % 50000);
    } else if (tmode == 1) {
        selection_target = total_avail + 1;
    } else {
        selection_target = 1 + static_cast<CAmount>(in.u32() % 200000);
    }
    int max_weight = static_cast<int>(in.u32() % 200000);
    if ((in.u8() & 3) == 0) max_weight = 400000;

    Wr rec;
    rec.i64(selection_target);
    rec.i64(change_target);
    rec.i32(max_weight);
    write_pool(rec, pool);

    Bytes lean_raw = call(lean_cs_coingrinder, rec);
    LeanRes lr = decode_res(lean_raw);

    auto core_pool = pool;
    CAmount core_change_target = g_cal_cg_zero_change_target ? CAmount{0} : change_target;
    auto core_res = wallet::CoinGrinder(core_pool, selection_target, core_change_target, max_weight);
    uint8_t core_st = core_err_status(core_res);
    count_ties(1, lr.tieFlags);

    if (core_st != lr.status) {
        std::fprintf(stderr, "CG status mismatch: core=%u lean=%u\n", core_st, lr.status);
        std::abort();
    }
    if (core_res) {
        const bool sffo = pool[0].m_subtract_fee_outputs;
        CAmount core_amt = sffo ? core_res->GetSelectedValue() : core_res->GetSelectedEffectiveValue();
        CAmount core_in_waste = core_input_waste(*core_res);
        if (core_amt != lr.selectedAmount ||
            core_res->GetSelectedValue() != lr.selectedValue ||
            core_res->GetSelectedEffectiveValue() != lr.selectedEffectiveValue ||
            core_res->GetWeight() != lr.selectedWeight ||
            core_res->GetInputSet().size() != lr.selectedInputCount ||
            core_in_waste != lr.inputWaste ||
            lr.totalWaste != 0 ||
            core_res->GetAlgoCompleted() != lr.algoCompleted ||
            core_res->GetSelectionsEvaluated() != lr.selectionsEvaluated) {
            std::fprintf(stderr,
                "CG result MISMATCH: amt=(%lld,%lld) val=(%lld,%lld) eff=(%lld,%lld) wt=(%d,%d) cnt=(%zu,%u) inw=(%lld,%lld) totw=%lld comp=(%d,%d) evals=(%zu,%llu)\n",
                static_cast<long long>(core_amt), static_cast<long long>(lr.selectedAmount),
                static_cast<long long>(core_res->GetSelectedValue()), static_cast<long long>(lr.selectedValue),
                static_cast<long long>(core_res->GetSelectedEffectiveValue()), static_cast<long long>(lr.selectedEffectiveValue),
                core_res->GetWeight(), lr.selectedWeight,
                core_res->GetInputSet().size(), lr.selectedInputCount,
                static_cast<long long>(core_in_waste), static_cast<long long>(lr.inputWaste),
                static_cast<long long>(lr.totalWaste),
                core_res->GetAlgoCompleted(), lr.algoCompleted,
                core_res->GetSelectionsEvaluated(), static_cast<unsigned long long>(lr.selectionsEvaluated));
            std::abort();
        }
    } else {
        check_err_fields("CG", lr);
    }
}

void fuzz_waste(FuzzIn& in)
{
    size_t count = 1 + (in.u8() % 32);
    bool sffo = (in.u8() & 1) != 0;
    CFeeRate eff_rate{static_cast<CAmount>(in.u32() % 50000)};
    CFeeRate lt_rate{static_cast<CAmount>(in.u32() % 50000)};

    std::vector<wallet::OutputGroup> pool;
    pool.reserve(count);
    CAmount sum_val = 0;
    CAmount sum_eff = 0;
    uint32_t total_inputs = 0;
    for (size_t i = 0; i < count; ++i) {
        size_t n_outs = 1 + (in.u8() % 4);
        wallet::OutputGroup g;
        g.m_long_term_feerate = lt_rate;
        g.m_subtract_fee_outputs = sffo;
        for (size_t j = 0; j < n_outs; ++j) {
            int ibytes = 41 + static_cast<int>(in.u8() % 200);
            CAmount fee = eff_rate.GetFee(ibytes) + static_cast<CAmount>(in.u32() % 2000);
            CAmount eff_val = 100 + static_cast<CAmount>(in.u32() % 500000);
            CAmount val = eff_val + fee;
            COutPoint op{Txid::FromUint256(make_txid_bytes(40000 + i)), static_cast<uint32_t>(j)};
            CTxOut txout{val, CScript()};
            auto coin = std::make_shared<wallet::COutput>(op, txout, 6, ibytes, true, true, 0, true, fee);
            g.Insert(coin, 0, 0);
        }
        sum_val += g.m_value;
        sum_eff += g.effective_value;
        total_inputs += static_cast<uint32_t>(g.m_outputs.size());
        pool.push_back(std::move(g));
    }

    CAmount bump_discount = static_cast<CAmount>(in.u32() % 5000);
    CAmount avail = sffo ? sum_val : (sum_eff + bump_discount);
    CAmount target = static_cast<CAmount>(in.u64() % static_cast<uint64_t>(std::max<CAmount>(1, avail + 1)));
    CAmount min_viable_change = static_cast<CAmount>(in.u32() % 50000);
    CAmount change_cost = static_cast<CAmount>(in.u32() % 50000);
    CAmount change_fee = static_cast<CAmount>(in.u32() % 20000);

    wallet::SelectionResult core_res{target, wallet::SelectionAlgorithm::MANUAL};
    for (const auto& g : pool) core_res.AddInput(g);
    if (!g_cal_no_bump_discount) core_res.SetBumpFeeDiscount(bump_discount);
    CAmount core_chg = core_res.GetChange(min_viable_change, change_fee);
    core_res.RecalculateWaste(min_viable_change, change_cost, change_fee);
    CAmount core_waste = core_res.GetWaste();

    uint8_t cb_mode = in.u8() % 3;
    uint32_t count_b = 1;
    if (cb_mode == 0) {
        uint32_t lo = static_cast<uint32_t>(pool.size());
        uint32_t span = (total_inputs >= lo) ? (total_inputs - lo + 2) : 1;
        count_b = lo + (in.u8() % span);
    } else if (cb_mode == 1) {
        count_b = total_inputs;
    } else {
        count_b = 1 + (in.u8() % 128);
    }
    CAmount waste_b = (in.u8() & 1) ? core_waste : (core_waste + static_cast<int32_t>(in.u32() % 21) - 10);
    wallet::SelectionResult core_b{target, wallet::SelectionAlgorithm::MANUAL};
    wallet::OutputSet outs_b;
    for (uint32_t i = 0; i < count_b; ++i) {
        COutPoint op{Txid::FromUint256(make_txid_bytes(80000 + i)), 0};
        CTxOut txout{target + 1000, CScript()};
        auto c = std::make_shared<wallet::COutput>(op, txout, 6, 68, true, true, 0, true, CAmount{0});
        c->long_term_fee = 0;
        outs_b.insert(c);
    }
    core_b.AddInputs(outs_b, false);
    core_b.RecalculateWaste(1, waste_b, 0);
    bool core_better = core_res < core_b;

    Wr rec;
    rec.i64(target);
    rec.i64(min_viable_change);
    rec.i64(change_cost);
    rec.i64(change_fee);
    rec.i64(bump_discount);
    rec.bl(!sffo);
    rec.i64(waste_b);
    rec.u32(count_b);
    write_pool(rec, pool);

    Bytes lean_raw = call(lean_cs_waste, rec);
    Rd rd{lean_raw.data(), lean_raw.size(), 0};
    CAmount lean_chg = rd.i64();
    CAmount lean_waste = rd.i64();
    uint32_t lean_in_cnt = rd.u32();
    bool lean_better = rd.bl();
    if (rd.o != lean_raw.size()) std::abort();

    if (core_chg != lean_chg || core_waste != lean_waste ||
        core_res.GetInputSet().size() != lean_in_cnt || core_better != lean_better) {
        std::fprintf(stderr, "WASTE mismatch: chg=(%lld,%lld) waste=(%lld,%lld) cnt=(%zu,%u) better=(%d,%d)\n",
            static_cast<long long>(core_chg), static_cast<long long>(lean_chg),
            static_cast<long long>(core_waste), static_cast<long long>(lean_waste),
            core_res.GetInputSet().size(), lean_in_cnt,
            core_better, lean_better);
        std::abort();
    }
}

void fuzz_knapsack(FuzzIn& in)
{
    auto pool = gen_pool(in, 60000);
    uint8_t kmode = in.u8() % 6;
    CAmount change_target = static_cast<CAmount>(in.u32() % 100000);
    int max_weight = static_cast<int>(in.u32() % 200000);
    if ((in.u8() & 3) == 0) max_weight = 400000;

    CAmount total_avail = 0;
    for (const auto& g : pool) total_avail += g.GetSelectionAmount();

    CAmount target = 1;
    if (kmode == 0) {
        size_t idx = in.u8() % pool.size();
        target = pool[idx].GetSelectionAmount();
    } else if (kmode == 1) {
        target = total_avail;
    } else if (kmode == 2) {
        target = total_avail + 1 + static_cast<CAmount>(in.u32() % 1000);
    } else if (kmode == 3) {
        target = 1 + static_cast<CAmount>(in.u64() % static_cast<uint64_t>(std::max<CAmount>(1, total_avail)));
    } else if (kmode == 4) {
        CAmount sub = 0;
        for (size_t i = 0; i < pool.size(); ++i) {
            if ((in.u8() & 1) != 0) sub += pool[i].GetSelectionAmount();
        }
        CAmount delta = static_cast<CAmount>(in.u8() % 17);
        target = std::max<CAmount>(1, sub > delta ? sub - delta : sub + delta);
    } else {
        target = 1 + static_cast<CAmount>(in.u32() % 200000);
    }

    uint64_t seed = in.u64();
    auto shuffled_pool = pool;
    FastRandomContext rng_trace{make_txid_bytes(seed)};
    std::shuffle(shuffled_pool.begin(), shuffled_pool.end(), rng_trace);

    Bytes rand_bits;
    size_t total_bits = static_cast<size_t>(2000) * shuffled_pool.size();
    rand_bits.assign((total_bits + 7) / 8, 0);
    for (size_t b = 0; b < total_bits; ++b) {
        if (rng_trace.randbool()) {
            rand_bits[b / 8] |= static_cast<uint8_t>(1U << (b % 8));
        }
    }

    Wr rec;
    rec.i64(target);
    rec.i64(change_target);
    rec.i32(max_weight);
    write_pool(rec, shuffled_pool);
    rec.u32(static_cast<uint32_t>(rand_bits.size()));
    rec.b.insert(rec.b.end(), rand_bits.begin(), rand_bits.end());

    Bytes lean_raw = call(lean_cs_knapsack, rec);
    LeanRes lr = decode_res(lean_raw);

    auto core_pool = pool;
    FastRandomContext rng{make_txid_bytes(seed)};
    CAmount core_change_target = g_cal_knapsack_zero_change_target ? CAmount{0} : change_target;
    auto core_res = wallet::KnapsackSolver(core_pool, target, core_change_target, rng, max_weight);
    uint8_t core_st = core_err_status(core_res);
    count_ties(3, lr.tieFlags);

    if (core_st != lr.status) {
        std::fprintf(stderr, "KNAPSACK status mismatch: core=%u lean=%u\n", core_st, lr.status);
        std::abort();
    }
    if (core_res) {
        const bool sffo = pool[0].m_subtract_fee_outputs;
        CAmount core_amt = sffo ? core_res->GetSelectedValue() : core_res->GetSelectedEffectiveValue();
        CAmount core_in_waste = core_input_waste(*core_res);
        if (core_amt != lr.selectedAmount ||
            core_res->GetWeight() != lr.selectedWeight ||
            core_res->GetInputSet().size() != lr.selectedInputCount ||
            core_res->GetSelectedValue() != lr.selectedValue ||
            core_res->GetSelectedEffectiveValue() != lr.selectedEffectiveValue ||
            core_in_waste != lr.inputWaste ||
            lr.totalWaste != 0 ||
            core_res->GetAlgoCompleted() != lr.algoCompleted) {
            std::fprintf(stderr,
                "KNAPSACK result MISMATCH: amt=(%lld,%lld) wt=(%d,%d) cnt=(%zu,%u) val=(%lld,%lld) eff=(%lld,%lld) inw=(%lld,%lld) totw=%lld comp=(%d,%d)\n",
                static_cast<long long>(core_amt), static_cast<long long>(lr.selectedAmount),
                core_res->GetWeight(), lr.selectedWeight,
                core_res->GetInputSet().size(), lr.selectedInputCount,
                static_cast<long long>(core_res->GetSelectedValue()), static_cast<long long>(lr.selectedValue),
                static_cast<long long>(core_res->GetSelectedEffectiveValue()), static_cast<long long>(lr.selectedEffectiveValue),
                static_cast<long long>(core_in_waste), static_cast<long long>(lr.inputWaste),
                static_cast<long long>(lr.totalWaste),
                core_res->GetAlgoCompleted(), lr.algoCompleted);
            std::abort();
        }
    } else {
        check_err_fields("KNAPSACK", lr);
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 4) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: fuzz_bnb(in); check_floor(0, "bnb", 1, 10); break;
    case 1: fuzz_coingrinder(in); check_floor(1, "coingrinder", 0, 10); break;
    case 2: fuzz_waste(in); break;
    case 3: fuzz_knapsack(in); check_floor(3, "knapsack", 2, 10); break;
    }
    return 0;
}
