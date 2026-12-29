#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <compare>
#include <optional>

#include <cluster_linearize.h>
#include <util/bitset.h>
#include <util/feefrac.h>

namespace {

using namespace tlac_common;

using SetType = BitSet<64>;
using DepGraph = cluster_linearize::DepGraph<SetType>;
using DepGraphIndex = cluster_linearize::DepGraphIndex;

constexpr size_t MAX_STEPS{16};
constexpr int MAX_TX{CLUSTERLINEARIZE_MAX_TX};

struct ObsState {
    uint64_t used{0};
    std::array<uint64_t, 8> anc{};
    std::array<uint64_t, 8> desc{};
    std::vector<int> lin;
    std::vector<std::pair<int64_t, int32_t>> chunks;
    int last_cmp{0};
    std::optional<bool> lin_opt;
    bool operator==(const ObsState&) const = default;
};

struct VarIdx {
    int used{-1};
    int fee{-1};
    int sz{-1};
    int anc{-1};
    int desc{-1};
    int lin{-1};
    int chunks{-1};
    int lastCmp{-1};
    int lastOp{-1};
    int isOpt{-1};
};

VarIdx g_v;

int cmp_code(std::partial_ordering o)
{
    if (o == std::partial_ordering::greater) return 1;
    if (o == std::partial_ordering::less) return -1;
    if (o == std::partial_ordering::equivalent) return 0;
    return 2;
}

uint64_t set_to_mask(const SetType& s)
{
    uint64_t m = 0;
    for (auto i : s) {
        if (i < 64) m |= (uint64_t{1} << i);
    }
    return m;
}

struct CoreHarness {
    DepGraph dg;
    std::vector<DepGraphIndex> lin;
    std::vector<FeeFrac> chunks;
    int last_cmp{0};
    std::optional<bool> lin_opt;

    void Reset()
    {
        dg = DepGraph{};
        lin.clear();
        chunks.clear();
        last_cmp = 0;
        lin_opt.reset();
    }

    static SetType MaskToSet(uint64_t m)
    {
        SetType r;
        for (int i = 0; i < 64; ++i) {
            if ((m >> i) & 1) r.Set(i);
        }
        return r;
    }

    void ApplyAction(const char* act_name, const tlac_v* vs, const ObsState& m_obs)
    {
        std::vector<FeeFrac> old_chunks = chunks;
        lin_opt.reset();
        const uint64_t prev_used = set_to_mask(dg.Positions());
        const std::string act = act_name ? act_name : "";
        if (act == "AddTx") {
            const uint64_t added = m_obs.used & ~prev_used;
            if (added == 0 || (added & (added - 1)) != 0) std::abort();
            const int idx = __builtin_ctzll(added);
            const int64_t f = fcn_int_at(vs[g_v.fee], idx);
            const int32_t s = static_cast<int32_t>(fcn_int_at(vs[g_v.sz], idx));
            DepGraphIndex got = dg.AddTransaction(FeeFrac{f, s});
            if (static_cast<int>(got) != idx) std::abort();
            lin.push_back(got);
        } else if (act == "AddDep") {
            tlac_v r = vs[g_v.lastOp];
            tlac_v kf{}, bf{}, pf{};
            if (!rec_try_get(r, "kind", &kf) || as_str(kf) != "add_dep" ||
                !rec_try_get(r, "b", &bf) || !rec_try_get(r, "ps", &pf)) {
                std::abort();
            }
            dg.AddDependencies(MaskToSet(to_int_mask64(pf)), static_cast<DepGraphIndex>(as_i32(bf)));
            lin.clear();
            dg.AppendTopo(lin, dg.Positions());
        } else if (act == "RemoveTx") {
            SetType del = MaskToSet(prev_used & ~m_obs.used);
            dg.RemoveTransactions(del);
            std::erase_if(lin, [&](DepGraphIndex x) { return del[x]; });
        } else if (act == "RunPostLinearize") {
            cluster_linearize::PostLinearize(dg, lin);
        } else if (act == "RunLinearize") {
            auto [new_lin, opt, cost] = cluster_linearize::Linearize(
                dg, 1000000ULL, 1ULL, cluster_linearize::IndexTxOrder{}, lin, true);
            (void)cost;
            lin = std::move(new_lin);
            lin_opt = opt;
        } else {
            std::fprintf(stderr, "clusterlinearize unknown action: %s\n", act.c_str());
            std::abort();
        }
        chunks = cluster_linearize::ChunkLinearization(dg, lin);
        last_cmp = cmp_code(CompareChunks(chunks, old_chunks));
    }

    ObsState Observe() const
    {
        ObsState o;
        o.used = set_to_mask(dg.Positions());
        for (int i = 0; i < MAX_TX; ++i) {
            if (dg.Positions()[i]) {
                o.anc[i] = set_to_mask(dg.Ancestors(i));
                o.desc[i] = set_to_mask(dg.Descendants(i));
            }
        }
        o.lin.reserve(lin.size());
        for (auto x : lin) o.lin.push_back(static_cast<int>(x));
        o.chunks.reserve(chunks.size());
        for (const auto& c : chunks) o.chunks.emplace_back(c.fee, c.size);
        o.last_cmp = last_cmp;
        o.lin_opt = lin_opt;
        return o;
    }
};

CoreHarness* g_core = nullptr;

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

ObsState ExtractModel(const tlac_v* vs, const char* act_name)
{
    ObsState o;
    o.used = to_int_mask64(vs[g_v.used]);
    for (int i = 0; i < MAX_TX; ++i) {
        tlac_v av{}, dv{};
        if (fcn_try_get_int(vs[g_v.anc], i, &av)) o.anc[i] = to_int_mask64(av);
        if (fcn_try_get_int(vs[g_v.desc], i, &dv)) o.desc[i] = to_int_mask64(dv);
    }
    for (int64_t x : to_int_vec(vs[g_v.lin])) o.lin.push_back(static_cast<int>(x));
    size_t nch = tlac_v_len(vs[g_v.chunks]);
    o.chunks.reserve(nch);
    for (size_t i = 1; i <= nch; ++i) {
        tlac_v c{}, fv{}, sv{};
        if (fcn_try_get_int(vs[g_v.chunks], static_cast<int64_t>(i), &c)) {
            int64_t cf = rec_try_get(c, "fee", &fv) ? as_int(fv) : 0;
            int32_t cs = rec_try_get(c, "size", &sv) ? static_cast<int32_t>(as_int(sv)) : 0;
            o.chunks.emplace_back(cf, cs);
        }
    }
    o.last_cmp = as_i32(vs[g_v.lastCmp]);
    if (act_name && std::strcmp(act_name, "RunLinearize") == 0) {
        o.lin_opt = as_bool(vs[g_v.isOpt]);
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
    g_v.used = var_index("used");
    g_v.fee = var_index("fee");
    g_v.sz = var_index("sz");
    g_v.anc = var_index("anc");
    g_v.desc = var_index("desc");
    g_v.lin = var_index("lin");
    g_v.chunks = var_index("chunks");
    g_v.lastCmp = var_index("lastCmp");
    g_v.lastOp = var_index("lastOp");
    g_v.isOpt = var_index("isOpt");
}

int run_bfs_mode()
{
    auto on_reset = [](size_t) -> bool {
        CoreHarness& h = get_core();
        h.Reset();
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        if (!(h.Observe() == ExtractModel(vs.data(), nullptr))) return mismatch(false, "clusterlinearize init mismatch");
        return true;
    };
    auto on_step = [](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState m_obs = ExtractModel(vs.data(), act_name);
        CoreHarness& h = get_core();
        h.ApplyAction(act_name, vs.data(), m_obs);
        ObsState c_obs = h.Observe();
        if (!(c_obs == m_obs)) {
            return mismatch(false, "clusterlinearize mismatch step %zu (%s): core=(used=%llu chunks=%zu cmp=%d) model=(used=%llu chunks=%zu cmp=%d)",
                            step_idx, act_name ? act_name : "",
                            static_cast<unsigned long long>(c_obs.used), c_obs.chunks.size(), c_obs.last_cmp,
                            static_cast<unsigned long long>(m_obs.used), m_obs.chunks.size(), m_obs.last_cmp);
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
        if (!(h.Observe() == ExtractModel(vs.data(), nullptr))) std::abort();
    };
    auto on_step = [&](const char* act_name, size_t step_idx) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState m_obs = ExtractModel(vs.data(), act_name);
        h.ApplyAction(act_name, vs.data(), m_obs);
        if (!(h.Observe() == m_obs)) {
            mismatch(true, "clusterlinearize fuzz mismatch step %zu (%s)", step_idx, act_name ? act_name : "");
        }
        return true;
    };
    return run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
