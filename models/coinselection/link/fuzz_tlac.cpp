#include "../../../tools/fuzz_tlac_common.h"

#include <outputtype.h>
#include <policy/feerate.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <uint256.h>
#include <util/translation.h>
#include <wallet/coinselection.h>

#include <algorithm>
#include <memory>
#include <numeric>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

constexpr size_t MAX_STEPS = 8;

struct VarIdx {
    int algo = -1;
    int sc = -1;
    int perm = -1;
    int addMode = -1;
    int res = -1;
};

VarIdx g_v;
bool g_initialized = false;

uint256 make_seed(uint64_t v)
{
    uint256 u;
    for (int i = 0; i < 8; ++i) {
        u.data()[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xff);
    }
    return u;
}

uint64_t find_seed_for_perm(const std::vector<size_t>& want, size_t nth = 0)
{
    const size_t n = want.size();
    std::vector<size_t> idx(n);
    for (uint64_t s = 0; s < 1000000; ++s) {
        FastRandomContext rng{make_seed(s)};
        std::iota(idx.begin(), idx.end(), 0);
        std::shuffle(idx.begin(), idx.end(), rng);
        if (idx == want) {
            if (nth == 0) return s;
            --nth;
        }
    }
    std::fprintf(stderr, "find_seed_for_perm failed\n");
    std::abort();
}

std::shared_ptr<wallet::COutput> make_coin(uint64_t id, CAmount val, int ibytes, int depth, bool from_me, CAmount bump, CFeeRate eff_rate, bool use_fee_ctor)
{
    COutPoint outpoint{Txid::FromUint256(make_seed(id)), 0};
    CTxOut txout{val, CScript()};
    std::shared_ptr<wallet::COutput> c;
    if (use_fee_ctor) {
        CAmount f = ibytes < 0 ? 0 : eff_rate.GetFee(ibytes);
        c = std::make_shared<wallet::COutput>(outpoint, txout, depth, ibytes, true, true, 0, from_me, f);
    } else {
        c = std::make_shared<wallet::COutput>(outpoint, txout, depth, ibytes, true, true, 0, from_me, eff_rate);
    }
    if (!c->HasEffectiveValue()) std::abort();
    if (bump > 0) {
        c->ApplyBumpFee(bump);
    }
    return c;
}

wallet::SelectionResult make_waste_dummy(CAmount target, int n_inputs, CAmount waste_val)
{
    wallet::SelectionResult r{target, wallet::SelectionAlgorithm::MANUAL};
    wallet::OutputSet outs;
    for (int i = 0; i < n_inputs; ++i) {
        COutPoint op{Txid::FromUint256(make_seed(100000 + n_inputs * 100 + i)), 0};
        CTxOut txout{target + 500, CScript()};
        auto c = std::make_shared<wallet::COutput>(op, txout, 6, 68, true, true, 0, true, CAmount{0});
        c->long_term_fee = 0;
        outs.insert(c);
    }
    r.AddInputs(outs, false);
    r.RecalculateWaste(1, waste_val, 0);
    if (r.GetWaste() != waste_val) std::abort();
    return r;
}

std::string algo_code(wallet::SelectionAlgorithm a)
{
    switch (a) {
    case wallet::SelectionAlgorithm::BNB: return "bnb";
    case wallet::SelectionAlgorithm::KNAPSACK: return "knapsack";
    case wallet::SelectionAlgorithm::SRD: return "srd";
    case wallet::SelectionAlgorithm::CG: return "cg";
    case wallet::SelectionAlgorithm::MANUAL: return "manual";
    }
    return "unknown";
}

struct CoinSpec {
    uint64_t id = 0;
    int64_t val = 0;
    int ibytes = 0;
    int depth = 0;
    bool from_me = false;
    int64_t bump = 0;
    size_t anc = 0;
    size_t clust = 0;
};

struct ScenarioSpec {
    std::string sc_id;
    std::string algo;
    std::string add_mode;
    int64_t eff_rate = 0;
    int64_t lt_rate = 0;
    bool sffo = false;
    int64_t target = 0;
    int64_t coc = 0;
    int64_t chg_fee = 0;
    int64_t mvc = 0;
    int64_t chg_target = 0;
    int max_w = 0;
    int64_t discount = 0;
    std::vector<size_t> perm;
    std::vector<std::vector<CoinSpec>> raw_groups;
};

ScenarioSpec read_scenario()
{
    ScenarioSpec s;
    tlac_v sc = tlac_common::cur_var(g_v.sc);
    tlac_v pv = tlac_common::cur_var(g_v.perm);
    s.sc_id = tlac_common::rec_str(sc, "id");
    s.algo = tlac_common::rec_str(sc, "algo");
    s.add_mode = tlac_common::as_cstr(tlac_common::cur_var(g_v.addMode));
    s.eff_rate = tlac_common::rec_int(sc, "effRate");
    s.lt_rate = tlac_common::rec_int(sc, "ltRate");
    s.sffo = tlac_common::rec_bool(sc, "sffo");
    s.target = tlac_common::rec_int(sc, "target");
    s.coc = tlac_common::rec_int(sc, "coc");
    s.chg_fee = tlac_common::rec_int(sc, "chgFee");
    s.mvc = tlac_common::rec_int(sc, "mvc");
    s.chg_target = tlac_common::rec_int(sc, "changeTarget");
    s.max_w = static_cast<int>(tlac_common::rec_int(sc, "maxW"));
    s.discount = tlac_common::rec_int(sc, "discount");

    size_t np = tlac_v_len(pv);
    s.perm.resize(np);
    for (size_t i = 0; i < np; ++i) {
        int64_t p1 = tlac_common::fcn_int_at(pv, static_cast<int64_t>(i + 1));
        if (p1 <= 0) std::abort();
        s.perm[i] = static_cast<size_t>(p1 - 1);
    }

    tlac_v raw = tlac_common::rec_get(sc, "rawGroups");
    size_t ng = tlac_v_len(raw);
    s.raw_groups.resize(ng);
    for (size_t gi = 0; gi < ng; ++gi) {
        tlac_v grp = tlac_common::fcn_get_int(raw, static_cast<int64_t>(gi + 1));
        size_t nc = tlac_v_len(grp);
        s.raw_groups[gi].resize(nc);
        for (size_t ci = 0; ci < nc; ++ci) {
            tlac_v c = tlac_common::fcn_get_int(grp, static_cast<int64_t>(ci + 1));
            CoinSpec cs;
            cs.id = static_cast<uint64_t>(tlac_common::rec_int(c, "id"));
            cs.val = tlac_common::rec_int(c, "val");
            cs.ibytes = static_cast<int>(tlac_common::rec_int(c, "ibytes"));
            cs.depth = static_cast<int>(tlac_common::rec_int(c, "depth"));
            cs.from_me = tlac_common::rec_bool(c, "fromMe");
            cs.bump = tlac_common::rec_int(c, "bump");
            cs.anc = static_cast<size_t>(tlac_common::rec_int(c, "anc"));
            cs.clust = static_cast<size_t>(tlac_common::rec_int(c, "clust"));
            s.raw_groups[gi][ci] = cs;
        }
    }
    return s;
}

struct CoreResult {
    bool is_meta = false;
    bool ok = false;
    bool err_max_w = false;
    int64_t sel_amt = 0;
    int64_t sel_val = 0;
    int64_t sel_eff = 0;
    int64_t weight = 0;
    int64_t n_inputs = 0;
    int64_t change = 0;
    int64_t waste = 0;
    int64_t tries = 0;
    bool completed = true;
    int64_t total_bump = 0;
    bool elig0 = false;
    bool elig1 = false;
    bool ord_lt = false;
    bool ord_eq_more = false;
    int64_t merged_target = 0;
    std::string merged_algo;
    int64_t cleared_w = 0;
    int64_t cleared_n = 0;
    int64_t types_count = 0;
    int64_t ct_small = 0;
    int64_t ct_mid = 0;
    int64_t ct_cap = 0;
};

void read_result(CoreResult& out, const ScenarioSpec& s, const wallet::SelectionResult& res)
{
    out.ok = true;
    out.sel_val = res.GetSelectedValue();
    out.sel_eff = res.GetSelectedEffectiveValue();
    out.sel_amt = s.sffo ? out.sel_val : out.sel_eff;
    out.weight = res.GetWeight();
    out.n_inputs = static_cast<int64_t>(res.GetInputSet().size());
    out.change = res.GetChange(s.mvc, s.chg_fee);
    out.waste = res.GetWaste();
    if (s.algo == "bnb" || s.algo == "cg") out.tries = static_cast<int64_t>(res.GetSelectionsEvaluated());
    out.completed = res.GetAlgoCompleted();
    out.total_bump = res.GetTotalBumpFees();
}

CoreResult eval_core(const ScenarioSpec& s, size_t ks_nth)
{
    FastRandomContext rng{make_seed(1)};
    CFeeRate eff_rate{s.eff_rate};
    CFeeRate lt_rate{s.lt_rate};
    wallet::CoinSelectionParams params{rng, 31, 68, s.chg_target, eff_rate, lt_rate, CFeeRate{1000}, 0, false, s.max_w};
    params.m_subtract_fee_outputs = s.sffo;
    params.m_change_fee = s.chg_fee;
    params.m_cost_of_change = s.coc;
    params.min_viable_change = s.mvc;

    wallet::OutputGroupTypeMap type_map;
    std::vector<wallet::OutputGroup> raw_groups;
    raw_groups.reserve(s.raw_groups.size());

    for (size_t gi = 0; gi < s.raw_groups.size(); ++gi) {
        wallet::OutputGroup grp{params};
        for (const auto& cs : s.raw_groups[gi]) {
            bool use_fee_ctor = (cs.id % 2 == 0) && (cs.ibytes != 0);
            auto coin = make_coin(cs.id, cs.val, cs.ibytes, cs.depth, cs.from_me, cs.bump, eff_rate, use_fee_ctor);
            grp.Insert(coin, cs.anc, cs.clust);
        }
        raw_groups.push_back(grp);
        OutputType ot = (s.algo == "meta" && gi % 2 == 1) ? OutputType::P2SH_SEGWIT : OutputType::BECH32;
        type_map.Push(grp, ot, true, true);
    }

    CoreResult out{};
    if (s.algo == "bnb" || s.algo == "cg" || s.algo == "srd" || s.algo == "knapsack") {
        auto res = [&]() -> util::Result<wallet::SelectionResult> {
            if (s.algo == "bnb") {
                auto pool = type_map.all_groups.positive_group;
                return wallet::SelectCoinsBnB(pool, s.target, s.coc, s.max_w);
            }
            if (s.algo == "cg") {
                auto pool = type_map.all_groups.positive_group;
                return wallet::CoinGrinder(pool, s.target, s.chg_target, s.max_w);
            }
            if (s.algo == "srd") {
                auto pool = type_map.all_groups.positive_group;
                FastRandomContext srd_rng{make_seed(find_seed_for_perm(s.perm))};
                return wallet::SelectCoinsSRD(pool, s.target, s.chg_fee, srd_rng, s.max_w);
            }
            auto pool = type_map.all_groups.mixed_group;
            FastRandomContext ks_rng{make_seed(find_seed_for_perm(s.perm, ks_nth))};
            return wallet::KnapsackSolver(pool, s.target, s.chg_target, ks_rng, s.max_w);
        }();
        if (res) {
            res->RecalculateWaste(s.mvc, s.coc, s.chg_fee);
            read_result(out, s, *res);
        } else {
            out.err_max_w = util::ErrorString(res).original.find("maximum weight") != std::string::npos;
        }
    } else if (s.algo == "waste") {
        wallet::SelectionResult res{s.target, wallet::SelectionAlgorithm::MANUAL};
        if (!raw_groups.empty()) {
            res.AddInput(raw_groups[0]);
            res.Clear();
        }
        if (s.add_mode == "inputs") {
            wallet::OutputSet outs;
            for (const auto& g : raw_groups) outs.insert(g.m_outputs.begin(), g.m_outputs.end());
            res.AddInputs(outs, s.sffo);
        } else if (s.add_mode == "group") {
            for (const auto& g : raw_groups) {
                res.AddInput(g);
            }
        } else {
            std::abort();
        }
        if (s.discount > 0) {
            res.SetBumpFeeDiscount(s.discount);
        }
        res.RecalculateWaste(s.mvc, s.coc, s.chg_fee);
        read_result(out, s, res);
    } else if (s.algo == "meta") {
        out.is_meta = true;
        out.ok = true;
        out.types_count = static_cast<int64_t>(type_map.TypesCount());
        wallet::CoinEligibilityFilter filt{1, 6, 3, 3};
        out.elig0 = raw_groups[0].EligibleForSpending(filt);
        out.elig1 = raw_groups[1].EligibleForSpending(filt);

        wallet::SelectionResult rClear{s.target / 2, wallet::SelectionAlgorithm::MANUAL};
        rClear.AddInput(raw_groups[0]);
        rClear.Clear();
        out.cleared_w = rClear.GetWeight();
        out.cleared_n = static_cast<int64_t>(rClear.GetInputSet().size());

        wallet::SelectionResult rA{s.target / 2, wallet::SelectionAlgorithm::MANUAL};
        rA.AddInput(raw_groups[0]);
        wallet::SelectionResult rB{s.target - s.target / 2, wallet::SelectionAlgorithm::BNB};
        rB.AddInput(raw_groups[1]);
        rA.Merge(rB);
        rA.RecalculateWaste(s.mvc, s.coc, s.chg_fee);

        auto d1 = make_waste_dummy(1000, 1, 100);
        auto d2 = make_waste_dummy(1000, 3, 200);
        auto d3 = make_waste_dummy(1000, 3, 100);
        out.ord_lt = (d1 < d2);
        out.ord_eq_more = (d3 < d1);

        FastRandomContext ct_rng{make_seed(42)};
        out.ct_small = wallet::GenerateChangeTarget(25000, s.chg_fee, ct_rng);
        out.ct_mid = wallet::GenerateChangeTarget(100000, s.chg_fee, ct_rng);
        out.ct_cap = wallet::GenerateChangeTarget(1000000, s.chg_fee, ct_rng);

        read_result(out, s, rA);
        out.merged_target = rA.GetTarget();
        out.merged_algo = algo_code(rA.GetAlgo());
    } else {
        std::abort();
    }
    return out;
}

bool result_matches(const CoreResult& c, tlac_v mr)
{
    bool m_ok = tlac_common::rec_bool(mr, "ok");
    if (c.ok != m_ok) return false;
    if (c.err_max_w != tlac_common::rec_bool(mr, "errMaxW")) return false;
    if (c.sel_amt != tlac_common::rec_int(mr, "selAmt")) return false;
    if (c.sel_val != tlac_common::rec_int(mr, "selVal")) return false;
    if (c.sel_eff != tlac_common::rec_int(mr, "selEff")) return false;
    if (c.weight != tlac_common::rec_int(mr, "weight")) return false;
    if (c.n_inputs != tlac_common::rec_int(mr, "nInputs")) return false;
    if (c.change != tlac_common::rec_int(mr, "change")) return false;
    if (c.waste != tlac_common::rec_int(mr, "waste")) return false;
    if (c.is_meta) {
        if (c.elig0 != tlac_common::rec_bool(mr, "elig0")) return false;
        if (c.elig1 != tlac_common::rec_bool(mr, "elig1")) return false;
        if (c.ord_lt != tlac_common::rec_bool(mr, "ordLt")) return false;
        if (c.ord_eq_more != tlac_common::rec_bool(mr, "ordEqMore")) return false;
        if (c.merged_target != tlac_common::rec_int(mr, "mergedTarget")) return false;
        if (c.merged_algo != tlac_common::rec_str(mr, "mergedAlgo")) return false;
        if (c.cleared_w != tlac_common::rec_int(mr, "clearedW")) return false;
        if (c.cleared_n != tlac_common::rec_int(mr, "clearedN")) return false;
        if (c.types_count != tlac_common::rec_int(mr, "typesCount")) return false;
        if (c.ct_small < tlac_common::rec_int(mr, "ctSmallLo") || c.ct_small > tlac_common::rec_int(mr, "ctSmallHi")) return false;
        if (c.ct_mid < tlac_common::rec_int(mr, "ctMidLo") || c.ct_mid > tlac_common::rec_int(mr, "ctMidHi")) return false;
        if (c.ct_cap < tlac_common::rec_int(mr, "ctCapLo") || c.ct_cap > tlac_common::rec_int(mr, "ctCapHi")) return false;
    }
    int64_t m_tries = m_ok ? tlac_common::rec_int(mr, "tries") : 0;
    bool m_comp = !m_ok || tlac_common::rec_bool(mr, "completed");
    int64_t m_bump = m_ok ? tlac_common::rec_int(mr, "totalBump") : 0;
    if (c.tries != m_tries) return false;
    if (c.completed != m_comp) return false;
    if (c.total_bump != m_bump) return false;
    return true;
}

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.algo = tlac_common::var_index("algo");
    g_v.sc = tlac_common::var_index("sc");
    g_v.perm = tlac_common::var_index("perm");
    g_v.addMode = tlac_common::var_index("addMode");
    g_v.res = tlac_common::var_index("res");
}

constexpr size_t KS_SEEDS_PER_PERM = 8;

bool check_knapsack_from_built(size_t step, size_t nth_lo, size_t nth_hi, bool abort_on_mismatch)
{
    ScenarioSpec s = read_scenario();
    if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
    size_t n = tlac_fuzz_next_count();
    for (size_t nth = nth_lo; nth < nth_hi; ++nth) {
        CoreResult c = eval_core(s, nth);
        bool found = false;
        for (size_t i = 0; i < n && !found; ++i) {
            found = result_matches(c, tlac_fuzz_succ_var(i, g_v.res));
        }
        if (!found) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "step %zu (knapsack %s seed#%zu): core outcome matched 0 of %zu model outcomes (ok=%d sel=%lld w=%lld)",
                step, s.sc_id.c_str(), nth, n, c.ok ? 1 : 0,
                static_cast<long long>(c.sel_amt), static_cast<long long>(c.weight));
        }
    }
    return true;
}

bool check_evaled(size_t step, const char* act, bool abort_on_mismatch)
{
    const char* algo = tlac_common::as_cstr(tlac_common::cur_var(g_v.algo));
    if (std::strcmp(algo, "knapsack") == 0) return true;
    ScenarioSpec s = read_scenario();
    CoreResult c = eval_core(s, 0);
    tlac_v mr = tlac_common::cur_var(g_v.res);
    if (!result_matches(c, mr)) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "step %zu (%s %s/%s): mismatch core=(ok=%d err=%d amt=%lld val=%lld eff=%lld w=%lld n=%lld chg=%lld wst=%lld tries=%lld comp=%d bump=%lld)",
            step, act, s.sc_id.c_str(), s.algo.c_str(),
            c.ok ? 1 : 0, c.err_max_w ? 1 : 0,
            static_cast<long long>(c.sel_amt), static_cast<long long>(c.sel_val),
            static_cast<long long>(c.sel_eff), static_cast<long long>(c.weight),
            static_cast<long long>(c.n_inputs), static_cast<long long>(c.change),
            static_cast<long long>(c.waste), static_cast<long long>(c.tries),
            c.completed ? 1 : 0, static_cast<long long>(c.total_bump));
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) { return true; },
        [](const char* act, size_t step_idx) {
            if (std::strcmp(act, "PickScenario") == 0) {
                if (std::strcmp(tlac_common::as_cstr(tlac_common::cur_var(g_v.algo)), "knapsack") == 0) {
                    return check_knapsack_from_built(step_idx, 0, KS_SEEDS_PER_PERM, false);
                }
                return true;
            }
            if (std::strcmp(act, "RunEval") == 0) return check_evaled(step_idx, act, false);
            return tlac_common::mismatch(false, "unknown action: %s", act);
        });
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {},
        [&](const char* act, size_t step_idx) {
            if (std::strcmp(act, "PickScenario") == 0) {
                if (std::strcmp(tlac_common::as_cstr(tlac_common::cur_var(g_v.algo)), "knapsack") == 0) {
                    size_t nth = (step_idx < size) ? static_cast<size_t>(data[step_idx] % 32) : 0;
                    check_knapsack_from_built(step_idx, nth, nth + 1, true);
                }
            } else if (std::strcmp(act, "RunEval") == 0) {
                check_evaled(step_idx, act, true);
            } else {
                std::abort();
            }
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
