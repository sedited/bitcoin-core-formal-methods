#include <cluster_linearize.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <util/bitset.h>
#include <util/feefrac.h>

#include <algorithm>
#include <compare>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <numeric>
#include <span>
#include <tuple>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_clusterlinearize_ClusterLinearize_Ffi(uint8_t builtin);
lean_object* lean_clusterlin_feefrac_cmp(lean_object* rec);
lean_object* lean_clusterlin_depgraph_ops(lean_object* rec);
lean_object* lean_clusterlin_compare_chunks(lean_object* rec);
lean_object* lean_clusterlin_chunk_linearize(lean_object* rec);
lean_object* lean_clusterlin_post_linearize(lean_object* rec);
lean_object* lean_clusterlin_merge_linearizations(lean_object* rec);
lean_object* lean_clusterlin_linearize(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

using SetType = BitSet<64>;
using Graph = cluster_linearize::DepGraph<SetType>;
using Idx = cluster_linearize::DepGraphIndex;

int g_forced_mode = -1;
bool g_cal_feefrac_tiebreak = false;
bool g_cal_depgraph_drop_anc = false;
bool g_cal_chunks_swap_order = false;
bool g_cal_chunklin_no_merge = false;
bool g_cal_postlin_noop = false;
bool g_cal_mergelin_ignore_l2 = false;
bool g_cal_linearize_zero_budget = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_clusterlinearize_ClusterLinearize_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"feefrac", "depgraph", "chunks", "chunklin", "postlin", "mergelin", "linearize"});
        g_cal_feefrac_tiebreak = lean_fuzz::cal_eq("feefrac_tiebreak");
        g_cal_depgraph_drop_anc = lean_fuzz::cal_eq("depgraph_drop_anc");
        g_cal_chunks_swap_order = lean_fuzz::cal_eq("chunks_swap_order");
        g_cal_chunklin_no_merge = lean_fuzz::cal_eq("chunklin_no_merge");
        g_cal_postlin_noop = lean_fuzz::cal_eq("postlin_noop");
        g_cal_mergelin_ignore_l2 = lean_fuzz::cal_eq("mergelin_ignore_l2");
        g_cal_linearize_zero_budget = lean_fuzz::cal_eq("linearize_zero_budget");
    });
}

struct Rd : lean_fuzz::Rd {
    using lean_fuzz::Rd::Rd;
    FeeFrac feefrac()
    {
        int64_t f = i64();
        int32_t s = i32();
        return FeeFrac{f, s};
    }
    std::vector<Idx> idx_vec()
    {
        uint32_t k = u32();
        std::vector<Idx> v;
        v.reserve(k);
        for (uint32_t i = 0; i < k; ++i) v.push_back(u32());
        return v;
    }
    std::vector<FeeFrac> ff_vec()
    {
        uint32_t k = u32();
        std::vector<FeeFrac> v;
        v.reserve(k);
        for (uint32_t i = 0; i < k; ++i) v.push_back(feefrac());
        return v;
    }
};

struct Wr : lean_fuzz::Wr {
    void feefrac(const FeeFrac& f)
    {
        i64(f.fee);
        i32(f.size);
    }
    void idx_vec(const std::vector<Idx>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (Idx x : xs) u32(x);
    }
    void ff_vec(const std::vector<FeeFrac>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (const auto& f : xs) feefrac(f);
    }
};

uint64_t mask_of(const SetType& s)
{
    uint64_t m = 0;
    for (auto i : s) m |= (uint64_t{1} << i);
    return m;
}

SetType set_of_mask(uint64_t m)
{
    SetType s;
    for (Idx i = 0; i < 64; ++i) {
        if ((m >> i) & 1ULL) s.Set(i);
    }
    return s;
}

uint8_t strong_ord_u8(std::strong_ordering o)
{
    if (std::is_lt(o)) return 0;
    if (std::is_eq(o)) return 1;
    return 2;
}

uint8_t part_ord_u8(std::partial_ordering o)
{
    if (std::is_lt(o)) return 0;
    if (std::is_eq(o)) return 1;
    if (std::is_gt(o)) return 2;
    return 3;
}

bool is_valid_perm_and_topo(const Graph& g, const std::vector<Idx>& lin)
{
    if (lin.size() != g.TxCount()) return false;
    SetType seen;
    for (Idx tx : lin) {
        if (tx >= g.PositionRange() || !g.Positions()[tx]) return false;
        if (seen[tx]) return false;
        seen.Set(tx);
        if (!g.Ancestors(tx).IsSubsetOf(seen)) return false;
    }
    return seen == g.Positions();
}

void check_cond(const char* name, bool ok)
{
    if (!ok) {
        std::fprintf(stderr, "MISMATCH in %s\n", name);
        std::abort();
    }
}

int64_t bounded_fee(FuzzIn& in)
{
    int64_t raw = in.i64();
    constexpr int64_t LIM = 100000000000000LL;
    if (raw == std::numeric_limits<int64_t>::min()) return -LIM;
    return raw % LIM;
}

int32_t pos_size(FuzzIn& in)
{
    return 1 + static_cast<int32_t>(in.u32() % 10000000U);
}

struct DagCase {
    Graph g;
    uint32_t n;
    std::vector<FeeFrac> fees;
    std::vector<std::pair<uint32_t, uint32_t>> edges;
    uint64_t del_mask;
    std::vector<Idx> topo1;
    std::vector<Idx> topo2;
};

void write_dag(Wr& w, const DagCase& dc)
{
    w.u32(dc.n);
    for (const auto& f : dc.fees) w.feefrac(f);
    w.u32(static_cast<uint32_t>(dc.edges.size()));
    for (const auto& e : dc.edges) {
        w.u32(e.first);
        w.u32(e.second);
    }
    w.u64(dc.del_mask);
}

std::vector<Idx> build_random_topo(const Graph& g, FuzzIn& in)
{
    std::vector<Idx> res;
    res.reserve(g.TxCount());
    SetType rem = g.Positions();
    SetType done;
    while (rem.Any()) {
        std::vector<Idx> ready;
        for (auto tx : rem) {
            SetType needed = g.Ancestors(tx);
            needed.Reset(tx);
            if (needed.IsSubsetOf(done)) ready.push_back(tx);
        }
        if (ready.empty()) break;
        Idx pick = ready[in.u8() % ready.size()];
        res.push_back(pick);
        rem.Reset(pick);
        done.Set(pick);
    }
    return res;
}

DagCase gen_dag(FuzzIn& in, uint32_t max_n)
{
    DagCase dc;
    uint8_t size_bucket = in.u8() % 4;
    if (size_bucket == 0) {
        dc.n = 1 + (in.u8() % std::min<uint32_t>(max_n, 8));
    } else if (size_bucket == 1) {
        dc.n = 1 + (in.u8() % std::min<uint32_t>(max_n, 20));
    } else if (size_bucket == 2) {
        dc.n = 1 + (in.u8() % std::min<uint32_t>(max_n, 40));
    } else {
        dc.n = 1 + (in.u8() % max_n);
    }

    uint8_t fee_mode = in.u8() % 5;
    int64_t base_fee = static_cast<int64_t>(in.u8() % 11) - 5;
    int32_t base_sz = 1 + static_cast<int32_t>(in.u8() % 4);
    dc.fees.reserve(dc.n);
    for (uint32_t i = 0; i < dc.n; ++i) {
        FeeFrac f{0, 1};
        if (fee_mode == 0) {
            f = FeeFrac{bounded_fee(in), pos_size(in)};
        } else if (fee_mode == 1) {
            int64_t fv = static_cast<int64_t>(in.u8() % 101) - 50;
            int32_t sv = 1 + static_cast<int32_t>(in.u8() % 5);
            f = FeeFrac{fv, sv};
        } else if (fee_mode == 2) {
            int64_t fv = (i < dc.n / 2) ? static_cast<int64_t>(in.u8() % 5) - 20
                                        : static_cast<int64_t>(in.u8() % 200) + 50;
            int32_t sv = 1 + static_cast<int32_t>(in.u8() % 10);
            f = FeeFrac{fv, sv};
        } else if (fee_mode == 3) {
            int32_t mult = 1 + static_cast<int32_t>(in.u8() % 6);
            f = FeeFrac{base_fee * mult, base_sz * mult};
        } else {
            int64_t fv = (in.u8() & 1) ? 0 : (static_cast<int64_t>(in.u8() % 41) - 20);
            int32_t sv = 1 + static_cast<int32_t>(in.u8() % 8);
            f = FeeFrac{fv, sv};
        }
        dc.fees.push_back(f);
        dc.g.AddTransaction(f);
    }

    std::vector<Idx> perm(dc.n);
    std::iota(perm.begin(), perm.end(), 0);
    for (uint32_t i = dc.n; i > 1; --i) {
        uint32_t j = in.u8() % i;
        std::swap(perm[i - 1], perm[j]);
    }

    uint8_t topo_mode = in.u8() % 5;
    if (topo_mode == 0) {
        uint8_t density = 1 + (in.u8() % 40);
        for (uint32_t i = 0; i < dc.n; ++i) {
            for (uint32_t j = i + 1; j < dc.n; ++j) {
                if ((in.u8() % 100) < density) {
                    dc.edges.emplace_back(perm[i], perm[j]);
                    dc.g.AddDependencies(SetType::Singleton(perm[i]), perm[j]);
                }
            }
        }
    } else if (topo_mode == 1) {
        uint8_t density = 40 + (in.u8() % 55);
        for (uint32_t i = 0; i < dc.n; ++i) {
            for (uint32_t j = i + 1; j < dc.n; ++j) {
                if ((in.u8() % 100) < density) {
                    dc.edges.emplace_back(perm[i], perm[j]);
                    dc.g.AddDependencies(SetType::Singleton(perm[i]), perm[j]);
                }
            }
        }
    } else if (topo_mode == 2) {
        uint32_t split = dc.n / 2;
        for (uint32_t i = 0; i < split; ++i) {
            for (uint32_t j = split; j < dc.n; ++j) {
                if ((in.u8() % 100) < 55) {
                    dc.edges.emplace_back(perm[i], perm[j]);
                    dc.g.AddDependencies(SetType::Singleton(perm[i]), perm[j]);
                }
            }
        }
    } else if (topo_mode == 3) {
        for (uint32_t i = 0; i + 1 < dc.n; ++i) {
            if ((in.u8() % 100) < 85) {
                dc.edges.emplace_back(perm[i], perm[i + 1]);
                dc.g.AddDependencies(SetType::Singleton(perm[i]), perm[i + 1]);
            }
        }
        for (uint32_t k = 0; k < dc.n / 2; ++k) {
            uint32_t a = in.u8() % dc.n;
            uint32_t b = in.u8() % dc.n;
            if (a < b) {
                dc.edges.emplace_back(perm[a], perm[b]);
                dc.g.AddDependencies(SetType::Singleton(perm[a]), perm[b]);
            }
        }
    } else {
        for (uint32_t j = 1; j < dc.n; ++j) {
            uint32_t p1 = in.u8() % j;
            dc.edges.emplace_back(perm[p1], perm[j]);
            dc.g.AddDependencies(SetType::Singleton(perm[p1]), perm[j]);
            if (j >= 2 && (in.u8() & 1)) {
                uint32_t p2 = in.u8() % j;
                dc.edges.emplace_back(perm[p2], perm[j]);
                dc.g.AddDependencies(SetType::Singleton(perm[p2]), perm[j]);
            }
        }
    }

    dc.del_mask = 0;
    if (dc.n >= 3 && (in.u8() % 4) == 0) {
        uint64_t raw_del = in.u64();
        uint64_t valid_bits = (dc.n == 64) ? ~uint64_t{0} : ((uint64_t{1} << dc.n) - 1);
        uint64_t cand = raw_del & valid_bits;
        if (cand != valid_bits) {
            dc.del_mask = cand;
            dc.g.RemoveTransactions(set_of_mask(dc.del_mask));
        }
    }

    dc.topo1.clear();
    for (Idx tx : perm) {
        if (tx < dc.g.PositionRange() && dc.g.Positions()[tx]) {
            dc.topo1.push_back(tx);
        }
    }
    dc.topo2 = build_random_topo(dc.g, in);
    return dc;
}

int64_t pick_range(FuzzIn& in, __int128 lo, __int128 hi)
{
    __int128 span = hi - lo + 1;
    uint8_t mode = in.u8() % 4;
    __int128 off = 0;
    if (mode == 0) {
        off = static_cast<__int128>(in.u64() % 1024);
    } else if (mode == 1) {
        off = span - 1 - static_cast<__int128>(in.u64() % 1024);
    } else {
        unsigned __int128 raw = (static_cast<unsigned __int128>(in.u64()) << 64) | in.u64();
        off = static_cast<__int128>(raw % static_cast<unsigned __int128>(span));
    }
    if (off < 0) off = 0;
    if (off >= span) off = span - 1;
    return static_cast<int64_t>(lo + off);
}

int64_t gen_i64(FuzzIn& in)
{
    constexpr __int128 MIN = std::numeric_limits<int64_t>::min();
    constexpr __int128 MAX = std::numeric_limits<int64_t>::max();
    switch (in.u8() % 6) {
    case 0: return in.i64();
    case 1: return pick_range(in, MAX - 1023, MAX);
    case 2: return pick_range(in, MIN, MIN + 1023);
    case 3: return pick_range(in, -1000, 1000);
    case 4: return pick_range(in, 0x200000000LL - 512, 0x200000000LL + 511);
    default: return pick_range(in, -(__int128{1} << 40), __int128{1} << 40);
    }
}

int32_t gen_i32(FuzzIn& in)
{
    constexpr int64_t MIN = std::numeric_limits<int32_t>::min();
    constexpr int64_t MAX = std::numeric_limits<int32_t>::max();
    switch (in.u8() % 5) {
    case 0: return in.i32();
    case 1: return static_cast<int32_t>(pick_range(in, MAX - 1023, MAX));
    case 2: return static_cast<int32_t>(pick_range(in, MIN, MIN + 1023));
    case 3: return static_cast<int32_t>(pick_range(in, -1000, 1000));
    default: return static_cast<int32_t>(pick_range(in, 0, MAX));
    }
}

FeeFrac gen_ff(FuzzIn& in)
{
    int32_t s = gen_i32(in);
    int64_t f = gen_i64(in);
    if (s == 0) f = 0;
    return FeeFrac{f, s};
}

FeeFrac gen_add_operand(FuzzIn& in, const FeeFrac& x, bool sub)
{
    constexpr __int128 MIN64 = std::numeric_limits<int64_t>::min();
    constexpr __int128 MAX64 = std::numeric_limits<int64_t>::max();
    constexpr __int128 MIN32 = std::numeric_limits<int32_t>::min();
    constexpr __int128 MAX32 = std::numeric_limits<int32_t>::max();
    __int128 flo = sub ? __int128{x.fee} - MAX64 : MIN64 - __int128{x.fee};
    __int128 fhi = sub ? __int128{x.fee} - MIN64 : MAX64 - __int128{x.fee};
    __int128 slo = sub ? __int128{x.size} - MAX32 : MIN32 - __int128{x.size};
    __int128 shi = sub ? __int128{x.size} - MIN32 : MAX32 - __int128{x.size};
    int64_t f = pick_range(in, std::max(flo, MIN64), std::min(fhi, MAX64));
    int32_t s = static_cast<int32_t>(pick_range(in, std::max(slo, MIN32), std::min(shi, MAX32)));
    return FeeFrac{f, s};
}

void fuzz_feefrac(FuzzIn& in)
{
    FeeFrac a = gen_ff(in);
    FeeFrac b;
    switch (in.u8() % 5) {
    case 0: b = a; break;
    case 1: b = FeeFrac{a.fee, gen_i32(in)}; break;
    case 2: b = FeeFrac{gen_i64(in), a.size}; break;
    case 3: {
        int64_t f0 = pick_range(in, -1000, 1000);
        int32_t s0 = static_cast<int32_t>(pick_range(in, 1, 1000));
        int32_t ka = static_cast<int32_t>(pick_range(in, 1, 1 << 20));
        int32_t kb = static_cast<int32_t>(pick_range(in, 1, 1 << 20));
        a = FeeFrac{f0 * ka, s0 * ka};
        b = FeeFrac{f0 * kb, s0 * kb};
        break;
    }
    default: b = gen_ff(in); break;
    }
    FeeFrac c = gen_ff(in);
    FeeFrac d = gen_add_operand(in, c, false);
    FeeFrac p = gen_ff(in);
    FeeFrac q = gen_add_operand(in, p, true);

    int32_t ev_size = static_cast<int32_t>(pick_range(in, 1, std::numeric_limits<int32_t>::max()));
    int64_t ev_fee;
    int32_t at_size;
    if (in.u8() % 3 == 0) {
        ev_fee = pick_range(in, -(__int128{1} << 32) + 1, (__int128{1} << 32) - 1);
        at_size = static_cast<int32_t>(pick_range(in, 0, std::numeric_limits<int32_t>::max()));
    } else {
        ev_fee = gen_i64(in);
        at_size = static_cast<int32_t>(pick_range(in, 0, ev_size));
    }
    FeeFrac ev{ev_fee, ev_size};

    Wr rec;
    rec.feefrac(a);
    rec.feefrac(b);
    rec.feefrac(c);
    rec.feefrac(d);
    rec.feefrac(p);
    rec.feefrac(q);
    rec.feefrac(ev);
    rec.i32(at_size);

    Wr core;
    core.u8(strong_ord_u8(ByRatio{a} <=> ByRatio{b}));
    core.u8(strong_ord_u8(g_cal_feefrac_tiebreak ? (ByRatio{a} <=> ByRatio{b}) : (ByRatioNegSize{a} <=> ByRatioNegSize{b})));
    core.bl(a.IsEmpty());
    core.bl(b.IsEmpty());
    FeeFrac e0{};
    core.bl(e0.IsEmpty());
    core.feefrac(e0);
    core.bl(a == b);
    core.feefrac(c + d);
    FeeFrac cc = c;
    cc += d;
    core.feefrac(cc);
    core.feefrac(p - q);
    FeeFrac pp = p;
    pp -= q;
    core.feefrac(pp);
    core.i64(ev.EvaluateFeeDown(at_size));
    core.i64(ev.EvaluateFeeUp(at_size));

    check_eq("feefrac", core.b, call(lean_clusterlin_feefrac_cmp, rec));
}

void fuzz_depgraph(FuzzIn& in)
{
    DagCase dc = gen_dag(in, 64);
    uint64_t q_mask = in.u64();
    uint32_t q_tx = in.u8() % 64;
    std::vector<Idx> app_lin;
    uint32_t app_k = in.u8() % 5;
    for (uint32_t i = 0; i < app_k; ++i) {
        app_lin.push_back(in.u8() % dc.n);
    }

    Wr rec;
    write_dag(rec, dc);
    rec.u64(q_mask);
    rec.u32(q_tx);
    rec.idx_vec(app_lin);

    SetType sub = set_of_mask(q_mask) & dc.g.Positions();
    Wr core;
    core.u64(mask_of(dc.g.Positions()));
    core.u32(dc.g.PositionRange());
    core.u32(dc.g.TxCount());
    core.bl(dc.g.IsAcyclic());
    core.bl(dc.g.IsConnected());
    core.bl(dc.g.IsConnected(sub));
    core.u32(dc.g.CountDependencies());
    core.feefrac(dc.g.FeeRate(sub));
    uint64_t cc = (q_tx < 64 && sub[q_tx]) ? mask_of(dc.g.GetConnectedComponent(sub, q_tx)) : 0;
    core.u64(cc);
    uint64_t fcc = sub.Any() ? mask_of(dc.g.FindConnectedComponent(sub)) : 0;
    core.u64(fcc);
    std::vector<Idx> pos;
    for (auto i : dc.g.Positions()) pos.push_back(i);
    core.u32(static_cast<uint32_t>(pos.size()));
    for (Idx i : pos) {
        core.u32(i);
        core.u64(mask_of(g_cal_depgraph_drop_anc ? SetType::Singleton(i) : dc.g.Ancestors(i)));
        core.u64(mask_of(dc.g.Descendants(i)));
        core.u64(mask_of(dc.g.GetReducedParents(i)));
        core.u64(mask_of(dc.g.GetReducedChildren(i)));
    }
    std::vector<Idx> app_out = app_lin;
    dc.g.AppendTopo(app_out, sub);
    core.idx_vec(app_out);

    check_eq("depgraph", core.b, call(lean_clusterlin_depgraph_ops, rec));
}

void fuzz_chunks(FuzzIn& in)
{
    uint32_t n0 = in.u8() % 24;
    uint32_t n1 = in.u8() % 24;
    std::vector<FeeFrac> c0, c1;
    c0.reserve(n0);
    c1.reserve(n1);
    Wr rec;
    rec.u32(n0);
    for (uint32_t i = 0; i < n0; ++i) {
        FeeFrac f{bounded_fee(in), pos_size(in)};
        c0.push_back(f);
        rec.feefrac(f);
    }
    rec.u32(n1);
    for (uint32_t i = 0; i < n1; ++i) {
        FeeFrac f{bounded_fee(in), pos_size(in)};
        c1.push_back(f);
        rec.feefrac(f);
    }

    Wr core;
    core.u8(part_ord_u8(g_cal_chunks_swap_order ? CompareChunks(c1, c0) : CompareChunks(c0, c1)));

    check_eq("chunks", core.b, call(lean_clusterlin_compare_chunks, rec));
}

void fuzz_chunklin(FuzzIn& in)
{
    DagCase dc = gen_dag(in, 64);
    const auto& lin = (in.u8() & 1) ? dc.topo1 : dc.topo2;

    Wr rec;
    write_dag(rec, dc);
    rec.idx_vec(lin);

    auto chunks = cluster_linearize::ChunkLinearization(dc.g, lin);
    if (g_cal_chunklin_no_merge) {
        chunks.clear();
        for (Idx tx : lin) chunks.push_back(dc.g.FeeRate(SetType::Singleton(tx)));
    }
    auto infos = cluster_linearize::ChunkLinearizationInfo(dc.g, lin);
    Wr core;
    core.ff_vec(chunks);
    core.u32(static_cast<uint32_t>(infos.size()));
    for (const auto& info : infos) {
        core.u64(mask_of(info.transactions));
        core.feefrac(info.feerate);
    }

    check_eq("chunklin", core.b, call(lean_clusterlin_chunk_linearize, rec));
}

void fuzz_postlin(FuzzIn& in)
{
    DagCase dc = gen_dag(in, 64);
    std::vector<Idx> lin = (in.u8() & 1) ? dc.topo1 : dc.topo2;

    Wr rec;
    write_dag(rec, dc);
    rec.idx_vec(lin);

    auto in_chunks = cluster_linearize::ChunkLinearization(dc.g, lin);
    std::vector<Idx> out_lin = lin;
    if (!g_cal_postlin_noop) {
        cluster_linearize::PostLinearize(dc.g, out_lin);
    }
    auto out_chunks = cluster_linearize::ChunkLinearization(dc.g, out_lin);
    auto cmp = CompareChunks(out_chunks, in_chunks);

    check_cond("postlin_core_topo", is_valid_perm_and_topo(dc.g, out_lin));
    check_cond("postlin_core_ge", std::is_gteq(cmp));

    Wr core;
    core.bl(dc.g.IsAcyclic());
    core.bl(is_valid_perm_and_topo(dc.g, lin));
    core.bl(is_valid_perm_and_topo(dc.g, out_lin));
    core.idx_vec(out_lin);
    core.ff_vec(out_chunks);
    core.u8(part_ord_u8(cmp));

    check_eq("postlin", core.b, call(lean_clusterlin_post_linearize, rec));
}

void fuzz_mergelin(FuzzIn& in)
{
    DagCase dc = gen_dag(in, 64);
    const auto& l1 = dc.topo1;
    const auto& l2 = dc.topo2;

    Wr rec;
    write_dag(rec, dc);
    rec.idx_vec(l1);
    rec.idx_vec(l2);

    Bytes lean = call(lean_clusterlin_merge_linearizations, rec);
    Rd rd{lean};
    bool lean_topo = rd.bl();
    auto merged = rd.idx_vec();
    auto lean_chunks = rd.ff_vec();
    uint8_t lean_cmp1 = rd.u8();
    uint8_t lean_cmp2 = rd.u8();

    check_cond("mergelin_lean_topo_flag", lean_topo);
    check_cond("mergelin_valid_perm_topo", is_valid_perm_and_topo(dc.g, merged));

    auto cpp_merged_chunks = cluster_linearize::ChunkLinearization(dc.g, merged);
    auto c1 = cluster_linearize::ChunkLinearization(dc.g, l1);
    auto c2 = cluster_linearize::ChunkLinearization(dc.g, l2);
    const auto& cmp_merged = g_cal_mergelin_ignore_l2 ? c1 : cpp_merged_chunks;
    check_cond("mergelin_chunks_exact", cmp_merged == lean_chunks);

    auto cmp1 = CompareChunks(cpp_merged_chunks, c1);
    auto cmp2 = CompareChunks(cpp_merged_chunks, c2);
    check_cond("mergelin_ge_left", std::is_gteq(cmp1));
    check_cond("mergelin_ge_right", std::is_gteq(cmp2));
    check_cond("mergelin_cmp1_exact", part_ord_u8(cmp1) == lean_cmp1);
    check_cond("mergelin_cmp2_exact", part_ord_u8(cmp2) == lean_cmp2);
}

void fuzz_linearize(FuzzIn& in)
{
    DagCase dc = gen_dag(in, 64);
    uint8_t budget_mode = in.u8() % 4;
    uint64_t max_cost = 1000000;
    if (budget_mode == 0) {
        max_cost = 1000000;
    } else if (budget_mode == 1) {
        max_cost = 50000;
    } else if (budget_mode == 2) {
        max_cost = static_cast<uint64_t>(in.u8()) * 40;
    } else {
        max_cost = static_cast<uint64_t>(in.u8()) * 5;
    }
    uint64_t rng_seed = in.u64();

    uint8_t old_mode = in.u8() % 3;
    std::vector<Idx> old_lin;
    bool is_topo = true;
    if (old_mode == 1) {
        old_lin = dc.topo2;
        is_topo = true;
    } else if (old_mode == 2) {
        old_lin = dc.topo1;
        std::reverse(old_lin.begin(), old_lin.end());
        is_topo = is_valid_perm_and_topo(dc.g, old_lin);
    }

    uint8_t order_mode = in.u8() % 3;
    std::vector<Idx> rank;
    if (order_mode != 0) {
        rank.resize(64);
        std::iota(rank.begin(), rank.end(), Idx{0});
        if (order_mode == 1) {
            std::reverse(rank.begin(), rank.end());
        } else {
            for (Idx i = 63; i > 0; --i) {
                Idx j = in.u8() % (i + 1);
                std::swap(rank[i], rank[j]);
            }
        }
    }

    Wr rec;
    write_dag(rec, dc);
    rec.u64(max_cost);
    rec.u64(rng_seed);
    rec.idx_vec(old_lin);
    rec.bl(is_topo);
    rec.idx_vec(rank);

    Bytes lean = call(lean_clusterlin_linearize, rec);
    Rd rd{lean};
    bool lean_topo = rd.bl();
    bool lean_opt = rd.bl();
    bool lean_st_opt = rd.bl();
    uint64_t lean_cost = rd.u64();
    uint8_t lean_diag_cmp = rd.u8();
    auto lean_lin = rd.idx_vec();
    auto lean_chunks = rd.ff_vec();

    check_cond("linearize_lean_topo_flag", lean_topo);
    check_cond("linearize_lean_valid_perm_topo", is_valid_perm_and_topo(dc.g, lean_lin));

    auto cpp_chunks_of_lean = cluster_linearize::ChunkLinearization(dc.g, lean_lin);
    check_cond("linearize_lean_chunks_exact", cpp_chunks_of_lean == lean_chunks);

    auto rank_order = [&](Idx a, Idx b) noexcept { return rank[a] <=> rank[b]; };
    uint64_t core_max_cost = g_cal_linearize_zero_budget ? 0ULL : max_cost;
    auto [cpp_lin, cpp_opt, cpp_cost] = order_mode == 0
        ? cluster_linearize::Linearize(dc.g, core_max_cost, rng_seed, cluster_linearize::IndexTxOrder{}, old_lin, is_topo)
        : cluster_linearize::Linearize(dc.g, core_max_cost, rng_seed, rank_order, old_lin, is_topo);
    check_cond("linearize_cpp_valid_perm_topo", is_valid_perm_and_topo(dc.g, cpp_lin));
    auto cpp_chunks = cluster_linearize::ChunkLinearization(dc.g, cpp_lin);

    check_cond("linearize_cost_exact", lean_cost == cpp_cost);
    check_cond("linearize_opt_exact", lean_opt == cpp_opt);
    check_cond("linearize_lin_exact", lean_lin == cpp_lin);
    check_cond("linearize_chunks_exact", lean_chunks == cpp_chunks);
    check_cond("linearize_diag_eq", std::is_eq(CompareChunks(lean_chunks, cpp_chunks)));

    if (!old_lin.empty() && is_topo) {
        auto old_chunks = cluster_linearize::ChunkLinearization(dc.g, old_lin);
        check_cond("linearize_lean_ge_old", std::is_gteq(CompareChunks(lean_chunks, old_chunks)));
        check_cond("linearize_cpp_ge_old", std::is_gteq(CompareChunks(cpp_chunks, old_chunks)));
    }

    std::vector<Idx> post_lean = lean_lin;
    cluster_linearize::PostLinearize(dc.g, post_lean);
    auto post_lean_chunks = cluster_linearize::ChunkLinearization(dc.g, post_lean);
    auto post_cmp = CompareChunks(post_lean_chunks, lean_chunks);
    check_cond("linearize_post_ge", std::is_gteq(post_cmp));

    if (lean_opt) {
        check_cond("linearize_lean_opt_state_check", lean_st_opt);
        check_cond("linearize_lean_opt_diag_eq", lean_diag_cmp == 1);
        check_cond("linearize_lean_opt_post_clean", std::is_eq(post_cmp));
    }

    if (lean_opt && cpp_opt) {
        auto cmp = CompareChunks(lean_chunks, cpp_chunks);
        check_cond("linearize_both_opt_eq", std::is_eq(cmp));
    } else if (lean_opt) {
        auto cmp = CompareChunks(lean_chunks, cpp_chunks);
        check_cond("linearize_lean_opt_ge_cpp", std::is_gteq(cmp));
    } else if (cpp_opt) {
        auto cmp = CompareChunks(cpp_chunks, lean_chunks);
        check_cond("linearize_cpp_opt_ge_lean", std::is_gteq(cmp));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn in{data, size};
    int mode = g_forced_mode;
    if (mode < 0) {
        uint8_t sel = in.u8() % 16;
        if (sel == 0) mode = 0;
        else if (sel <= 2) mode = 1;
        else if (sel == 3) mode = 2;
        else if (sel <= 5) mode = 3;
        else if (sel <= 7) mode = 4;
        else if (sel <= 10) mode = 5;
        else mode = 6;
    }
    switch (mode) {
    case 0: fuzz_feefrac(in); break;
    case 1: fuzz_depgraph(in); break;
    case 2: fuzz_chunks(in); break;
    case 3: fuzz_chunklin(in); break;
    case 4: fuzz_postlin(in); break;
    case 5: fuzz_mergelin(in); break;
    default: fuzz_linearize(in); break;
    }
    return 0;
}
