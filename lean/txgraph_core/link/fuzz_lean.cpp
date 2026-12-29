#include <cluster_linearize.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <txgraph.h>
#include <util/bitset.h>
#include <util/feefrac.h>

#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <memory>
#include <numeric>
#include <span>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_txgraph__core_Ffi(uint8_t builtin);
lean_object* lean_txgraph_state_init(uint32_t max_count, uint64_t max_size, uint64_t acceptable_cost);
lean_object* lean_txgraph_state_query(lean_object* st, lean_object* rec);
lean_object* lean_txgraph_state_step(lean_object* st, lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Rd;
using lean_fuzz::from_lean_bytes;
using lean_fuzz::to_lean_bytes;

using SetType = BitSet<64>;
using Graph = cluster_linearize::DepGraph<SetType>;
using Idx = cluster_linearize::DepGraphIndex;

constexpr uint32_t MAX_SLOTS = 128;

bool g_cal_relax_cluster_count = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_txgraph__core_Ffi, [] {
        g_cal_relax_cluster_count = lean_fuzz::cal_eq("relax_cluster_count");
    });
}

struct Wr : lean_fuzz::Wr {
    void feefrac(const FeeFrac& f)
    {
        i64(f.fee);
        i32(f.size);
    }
    void u32_vec(const std::vector<uint32_t>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (uint32_t x : xs) u32(x);
    }
    void ff_vec(const std::vector<FeeFrac>& xs)
    {
        u32(static_cast<uint32_t>(xs.size()));
        for (const auto& f : xs) feefrac(f);
    }
};

uint8_t strong_ord_u8(std::strong_ordering o)
{
    if (std::is_lt(o)) return 0;
    if (std::is_eq(o)) return 1;
    return 2;
}

struct FuzzRef final : public TxGraph::Ref {
    uint32_t slot{0};
    uint64_t txid{0};
    FuzzRef() noexcept = default;
    FuzzRef(uint32_t s, uint64_t id) noexcept : slot(s), txid(id) {}
    FuzzRef(FuzzRef&& other) noexcept : TxGraph::Ref(std::move(other)), slot(other.slot), txid(other.txid) {}
};

uint32_t ref_slot(const TxGraph::Ref* r)
{
    if (!r) {
        std::fprintf(stderr, "MISMATCH: null TxGraph::Ref* returned by Core\n");
        std::abort();
    }
    return static_cast<const FuzzRef*>(r)->slot;
}

std::vector<uint32_t> refs_to_slots(const std::vector<TxGraph::Ref*>& refs)
{
    std::vector<uint32_t> out;
    out.reserve(refs.size());
    for (TxGraph::Ref* r : refs) out.push_back(ref_slot(r));
    return out;
}

struct LeanStatus {
    bool have_staging{false};
    bool over_main{false};
    bool over_top{false};
    uint32_t main_cnt{0};
    uint32_t top_cnt{0};
};

struct StatefulBridge {
    lean_object* st{nullptr};
    size_t step_num{0};

    StatefulBridge(uint32_t mc, uint64_t ms, uint64_t ac)
        : st(lean_txgraph_state_init(mc, ms, ac))
    {
    }

    ~StatefulBridge()
    {
        if (st) lean_dec(st);
    }

    Bytes query(const Wr& rec)
    {
        lean_inc(st);
        return from_lean_bytes(lean_txgraph_state_query(st, to_lean_bytes(rec.b)));
    }

    void step(const Wr& rec, const char* tag)
    {
        lean_object* pair = lean_txgraph_state_step(st, to_lean_bytes(rec.b));
        lean_object* next_st = lean_ctor_get(pair, 0);
        lean_inc(next_st);
        lean_object* resp_obj = lean_ctor_get(pair, 1);
        lean_inc(resp_obj);
        lean_dec(pair);
        st = next_st;
        Bytes resp = from_lean_bytes(resp_obj);
        if (resp.size() < 2 || resp[0] != 1) {
            uint8_t code = resp.size() >= 2 ? resp[1] : 255;
            std::fprintf(stderr, "STATEFUL MISMATCH at step=%zu op=%s code=%u\n", step_num, tag, code);
            std::abort();
        }
    }

    LeanStatus status()
    {
        Wr w;
        w.u8(0);
        Bytes resp = query(w);
        Rd r{resp, 0};
        LeanStatus s;
        s.have_staging = r.bl();
        s.over_main = r.bl();
        s.over_top = r.bl();
        s.main_cnt = r.u32();
        s.top_cnt = r.u32();
        return s;
    }

    bool can_add_dep(uint32_t p, uint32_t c)
    {
        Wr w;
        w.u8(1);
        w.u32(p);
        w.u32(c);
        Bytes resp = query(w);
        Rd r{resp, 0};
        return r.bl();
    }

    std::vector<uint32_t> removal_closure(uint32_t id, bool is_desc, bool both_levels)
    {
        Wr w;
        w.u8(2);
        w.u32(id);
        w.bl(is_desc);
        w.bl(both_levels);
        Bytes resp = query(w);
        Rd r{resp, 0};
        uint32_t n = r.u32();
        std::vector<uint32_t> out;
        out.reserve(n);
        for (uint32_t i = 0; i < n; ++i) out.push_back(r.u32());
        return out;
    }

    std::pair<bool, bool> exists_in(uint32_t id)
    {
        Wr w;
        w.u8(3);
        w.u32(id);
        Bytes resp = query(w);
        Rd r{resp, 0};
        bool em = r.bl();
        bool et = r.bl();
        return {em, et};
    }
};

int64_t stateful_fee(FuzzIn& in, bool wide)
{
    if (!wide) {
        uint8_t b = in.u8();
        return static_cast<int64_t>(b) - 32;
    }
    int64_t raw = in.i64();
    constexpr int64_t LIM = 0x7ffffffffffffLL;
    if (raw == std::numeric_limits<int64_t>::min()) return -LIM;
    return raw % LIM;
}

int32_t stateful_size(FuzzIn& in, bool wide, uint64_t max_cluster_size)
{
    if (!wide) {
        return 1 + static_cast<int32_t>(in.u8());
    }
    uint32_t r = in.u32();
    if ((r & 15) == 0 && max_cluster_size < 0x3fffffULL) {
        return static_cast<int32_t>(std::min<uint64_t>(max_cluster_size + 1 + (r >> 4) % 64, 0x3fffffULL));
    }
    return 1 + static_cast<int32_t>(r % 0x3fffffU);
}

void fuzz_stateful(FuzzIn& in)
{
    if (in.n < 8) return;
    uint8_t cfg = in.u8();
    uint32_t max_cluster_count = 1;
    uint64_t max_cluster_size = 1;
    switch (cfg & 3) {
    case 0:
        max_cluster_count = 1 + (in.u8() % 8);
        max_cluster_size = 1 + (in.u32() % 4096U);
        break;
    case 1:
        max_cluster_count = 4 + (in.u8() % 29);
        max_cluster_size = 100 + (in.u32() % 1000000U);
        break;
    case 2:
        max_cluster_count = 1 + (in.u8() % MAX_CLUSTER_COUNT_LIMIT);
        max_cluster_size = 1 + (in.u64() % (0x3fffffULL * MAX_CLUSTER_COUNT_LIMIT));
        break;
    default:
        max_cluster_count = MAX_CLUSTER_COUNT_LIMIT;
        max_cluster_size = 100000ULL + (in.u64() % (0x3fffffULL * MAX_CLUSTER_COUNT_LIMIT - 100000ULL));
        break;
    }
    uint64_t acceptable_cost = (cfg & 4) ? (in.u32() % 10001U) : (in.u8() % 64U);

    auto fallback = [](const TxGraph::Ref& a, const TxGraph::Ref& b) noexcept {
        return static_cast<const FuzzRef&>(a).txid <=> static_cast<const FuzzRef&>(b).txid;
    };
    uint32_t core_max_cluster_count = g_cal_relax_cluster_count
        ? (max_cluster_count < MAX_CLUSTER_COUNT_LIMIT ? max_cluster_count + 1 : max_cluster_count - 1)
        : max_cluster_count;
    auto graph = MakeTxGraph(core_max_cluster_count, max_cluster_size, acceptable_cost, fallback);
    StatefulBridge lean(max_cluster_count, max_cluster_size, acceptable_cost);

    std::array<std::unique_ptr<FuzzRef>, MAX_SLOTS + 1> slots;
    slots[0] = std::make_unique<FuzzRef>(0, 0);
    std::vector<uint32_t> alloc_slots;
    uint64_t next_txid = 1;

    struct ActiveBB {
        uint32_t bid;
        std::unique_ptr<TxGraph::BlockBuilder> ptr;
    };
    std::vector<ActiveBB> bbs;
    uint32_t next_bid = 1;

    auto get_ref = [&](uint32_t s) -> const FuzzRef& {
        if (s <= MAX_SLOTS && slots[s]) return *slots[s];
        return *slots[0];
    };

    auto pick_slot = [&]() -> uint32_t {
        if (alloc_slots.empty() || (in.u8() % 16) == 0) return 0;
        return alloc_slots[in.u8() % alloc_slots.size()];
    };

    auto find_free_slot = [&]() -> uint32_t {
        for (uint32_t s = 1; s <= MAX_SLOTS; ++s) {
            if (!slots[s]) return s;
        }
        return 0;
    };

    auto cluster_slots = [&](uint32_t s, TxGraph::Level level) {
        return refs_to_slots(graph->GetCluster(get_ref(s), level));
    };

    auto emit_slot_lins = [&](Wr& w, TxGraph::Level level) {
        w.u32(1 + static_cast<uint32_t>(alloc_slots.size()));
        w.u32(0);
        w.u32_vec(cluster_slots(0, level));
        for (uint32_t s : alloc_slots) {
            w.u32(s);
            w.u32_vec(cluster_slots(s, level));
        }
    };

    auto do_work = [&](const LeanStatus& st, uint64_t cost) {
        bool done = graph->DoWork(cost);
        std::vector<std::pair<bool, std::pair<uint32_t, std::vector<uint32_t>>>> lins;
        if (done) {
            if (st.have_staging && !st.over_top) {
                lins.push_back({true, {0, cluster_slots(0, TxGraph::Level::TOP)}});
                for (uint32_t s : alloc_slots) lins.push_back({true, {s, cluster_slots(s, TxGraph::Level::TOP)}});
            }
            if (!st.over_main && bbs.empty()) {
                lins.push_back({false, {0, cluster_slots(0, TxGraph::Level::MAIN)}});
                for (uint32_t s : alloc_slots) lins.push_back({false, {s, cluster_slots(s, TxGraph::Level::MAIN)}});
            }
        }
        Wr w;
        w.u8(25);
        w.bl(done);
        w.u64(cost);
        w.u32(static_cast<uint32_t>(lins.size()));
        for (const auto& [top, sl] : lins) {
            w.bl(top);
            w.u32(sl.first);
            w.u32_vec(sl.second);
        }
        lean.step(w, "DoWork");
    };

    auto drop_alloc_slot = [&](uint32_t s) {
        auto it = std::find(alloc_slots.begin(), alloc_slots.end(), s);
        if (it != alloc_slots.end()) alloc_slots.erase(it);
    };

    auto check_basic = [&](bool check_mem) {
        graph->SanityCheck();
        bool have_stg = graph->HaveStaging();
        bool over_m = graph->IsOversized(TxGraph::Level::MAIN);
        bool over_t = graph->IsOversized(TxGraph::Level::TOP);
        uint32_t cnt_m = graph->GetTransactionCount(TxGraph::Level::MAIN);
        uint32_t cnt_t = graph->GetTransactionCount(TxGraph::Level::TOP);
        bool mem_zero = false;
        if (check_mem) {
            size_t mem1 = graph->GetMainMemoryUsage();
            size_t mem2 = graph->GetMainMemoryUsage();
            if (mem1 != mem2) {
                std::fprintf(stderr, "STATEFUL MISMATCH: GetMainMemoryUsage unstable\n");
                std::abort();
            }
            mem_zero = (mem1 == 0);
        }
        Wr w;
        w.u8(9);
        w.bl(have_stg);
        w.bl(over_m);
        w.bl(over_t);
        w.u32(cnt_m);
        w.u32(cnt_t);
        w.bl(check_mem);
        w.bl(mem_zero);
        uint32_t n_chk = 1 + static_cast<uint32_t>(alloc_slots.size());
        w.u32(n_chk);
        auto emit_slot = [&](uint32_t s) {
            const FuzzRef& rf = get_ref(s);
            w.u32(s);
            w.bl(graph->Exists(rf, TxGraph::Level::MAIN));
            w.bl(graph->Exists(rf, TxGraph::Level::TOP));
            w.feefrac(graph->GetIndividualFeerate(rf));
        };
        emit_slot(0);
        for (uint32_t s : alloc_slots) emit_slot(s);
        lean.step(w, "CheckBasic");
    };

    check_basic(true);

    constexpr size_t MAX_STEPS = 200;
    for (size_t step = 0; step < MAX_STEPS && !in.eof(); ++step) {
        lean.step_num = step + 1;
        uint8_t raw_cmd = in.u8();
        bool alt = (raw_cmd & 1) != 0;
        bool is_top = (raw_cmd & 2) == 0;
        TxGraph::Level lvl = is_top ? TxGraph::Level::TOP : TxGraph::Level::MAIN;
        uint8_t action = (raw_cmd >> 2) % 24;

        LeanStatus st = lean.status();
        bool can_mut_top = bbs.empty() || st.have_staging;

        if (action <= 4) {
            uint32_t batch = 1 + in.u8() % 8;
            for (uint32_t k = 0; k < batch && can_mut_top; ++k) {
                uint32_t s = find_free_slot();
                if (s == 0) break;
                int64_t fee = stateful_fee(in, alt);
                int32_t sz = stateful_size(in, alt, max_cluster_size);
                slots[s] = std::make_unique<FuzzRef>(s, next_txid++);
                alloc_slots.push_back(s);
                graph->AddTransaction(*slots[s], FeePerWeight{fee, sz});
                Wr w;
                w.u8(0);
                w.u32(s);
                w.feefrac(FeeFrac{fee, sz});
                w.u64(slots[s]->txid);
                lean.step(w, "AddTransaction");
                uint32_t nparents = in.u8() % 4;
                for (uint32_t i = 0; i < nparents && alloc_slots.size() > 1; ++i) {
                    uint32_t p = alloc_slots[in.u8() % alloc_slots.size()];
                    graph->AddDependency(get_ref(p), get_ref(s));
                    Wr wd;
                    wd.u8(1);
                    wd.u32(p);
                    wd.u32(s);
                    lean.step(wd, "AddTransactionParent");
                }
            }
        } else if (action <= 8) {
            if (can_mut_top && !alloc_slots.empty()) {
                uint32_t p = pick_slot();
                uint32_t c = pick_slot();
                if (lean.can_add_dep(p, c)) {
                    graph->AddDependency(get_ref(p), get_ref(c));
                    Wr w;
                    w.u8(1);
                    w.u32(p);
                    w.u32(c);
                    lean.step(w, "AddDependency");
                }
            }
        } else if (action == 9) {
            if (can_mut_top) {
                uint32_t t = pick_slot();
                auto cl = lean.removal_closure(t, alt, false);
                for (size_t i = cl.size(); i > 1; --i) {
                    size_t j = in.u8() % i;
                    std::swap(cl[i - 1], cl[j]);
                }
                for (uint32_t id : cl) {
                    graph->RemoveTransaction(get_ref(id));
                    Wr w;
                    w.u8(2);
                    w.u32(id);
                    lean.step(w, "RemoveTransaction");
                }
            }
        } else if (action == 10) {
            if (!alloc_slots.empty()) {
                uint32_t t = alloc_slots[in.u8() % alloc_slots.size()];
                if (bbs.empty()) {
                    auto cl = lean.removal_closure(t, alt, true);
                    for (size_t i = cl.size(); i > 1; --i) {
                        size_t j = in.u8() % i;
                        std::swap(cl[i - 1], cl[j]);
                    }
                    for (uint32_t id : cl) {
                        if (id >= 1 && id <= MAX_SLOTS && slots[id]) {
                            slots[id].reset();
                            drop_alloc_slot(id);
                        }
                        Wr w;
                        w.u8(3);
                        w.u32(id);
                        lean.step(w, "DestroyRef");
                    }
                } else {
                    auto [em, et] = lean.exists_in(t);
                    if (!em && !et && slots[t]) {
                        slots[t].reset();
                        drop_alloc_slot(t);
                        Wr w;
                        w.u8(3);
                        w.u32(t);
                        lean.step(w, "DestroyRefDead");
                    }
                }
            }
        } else if (action == 11) {
            if (bbs.empty()) {
                uint32_t t = pick_slot();
                int64_t fee = stateful_fee(in, alt);
                graph->SetTransactionFee(get_ref(t), fee);
                Wr w;
                w.u8(4);
                w.u32(t);
                w.i64(fee);
                lean.step(w, "SetTransactionFee");
            }
        } else if (action == 12) {
            if (!st.have_staging) {
                graph->StartStaging();
                Wr w;
                w.u8(5);
                lean.step(w, "StartStaging");
            } else if (alt && bbs.empty()) {
                graph->CommitStaging();
                Wr w;
                w.u8(6);
                lean.step(w, "CommitStaging");
            } else {
                graph->AbortStaging();
                Wr w;
                w.u8(7);
                lean.step(w, "AbortStaging");
            }
        } else if (action == 13) {
            if (can_mut_top) {
                auto rem = graph->Trim();
                Wr w;
                w.u8(8);
                w.u32_vec(refs_to_slots(rem));
                lean.step(w, "Trim");
            }
        } else if (action == 14) {
            uint64_t cost = alt ? (in.u32() % 10001U) : (in.u8());
            do_work(st, cost);
        } else if (action == 15) {
            bool lvl_over = is_top ? st.over_top : st.over_main;
            if (!lvl_over) {
                uint32_t t = pick_slot();
                if (alt) {
                    auto res = graph->GetDescendants(get_ref(t), lvl);
                    Wr w;
                    w.u8(11);
                    w.bl(is_top);
                    w.u32(t);
                    w.u32_vec(refs_to_slots(res));
                    lean.step(w, "GetDescendants");
                } else {
                    auto res = graph->GetAncestors(get_ref(t), lvl);
                    Wr w;
                    w.u8(10);
                    w.bl(is_top);
                    w.u32(t);
                    w.u32_vec(refs_to_slots(res));
                    lean.step(w, "GetAncestors");
                }
            }
        } else if (action == 16) {
            bool lvl_over = is_top ? st.over_top : st.over_main;
            if (!lvl_over) {
                uint32_t k = in.u8() % 16;
                std::vector<uint32_t> arg_slots;
                std::vector<const TxGraph::Ref*> arg_ptrs;
                arg_slots.reserve(k);
                arg_ptrs.reserve(k);
                for (uint32_t i = 0; i < k; ++i) {
                    uint32_t s = pick_slot();
                    arg_slots.push_back(s);
                    arg_ptrs.push_back(&get_ref(s));
                }
                if (alt) {
                    auto res = graph->GetDescendantsUnion(arg_ptrs, lvl);
                    Wr w;
                    w.u8(13);
                    w.bl(is_top);
                    w.u32_vec(arg_slots);
                    w.u32_vec(refs_to_slots(res));
                    lean.step(w, "GetDescendantsUnion");
                } else {
                    auto res = graph->GetAncestorsUnion(arg_ptrs, lvl);
                    Wr w;
                    w.u8(12);
                    w.bl(is_top);
                    w.u32_vec(arg_slots);
                    w.u32_vec(refs_to_slots(res));
                    lean.step(w, "GetAncestorsUnion");
                }
            }
        } else if (action == 17) {
            bool lvl_over = is_top ? st.over_top : st.over_main;
            if (!lvl_over) {
                uint32_t k = in.u8() % 24;
                std::vector<uint32_t> arg_slots;
                std::vector<const TxGraph::Ref*> arg_ptrs;
                arg_slots.reserve(k);
                arg_ptrs.reserve(k);
                for (uint32_t i = 0; i < k; ++i) {
                    uint32_t s = pick_slot();
                    arg_slots.push_back(s);
                    arg_ptrs.push_back(&get_ref(s));
                }
                uint32_t dc = graph->CountDistinctClusters(arg_ptrs, lvl);
                Wr w;
                w.u8(14);
                w.bl(is_top);
                w.u32_vec(arg_slots);
                w.u32(dc);
                lean.step(w, "CountDistinctClusters");
            }
        } else if (action == 18) {
            bool lvl_over = is_top ? st.over_top : st.over_main;
            if (!lvl_over) {
                uint32_t t = pick_slot();
                auto cl = graph->GetCluster(get_ref(t), lvl);
                auto cl_slots = refs_to_slots(cl);
                bool check_cfr = (!is_top || !st.have_staging);
                Wr w;
                w.u8(15);
                w.bl(is_top);
                w.u32(t);
                w.u32_vec(cl_slots);
                w.bl(check_cfr);
                if (check_cfr) {
                    std::vector<FeeFrac> cfrs;
                    cfrs.reserve(cl.size());
                    for (TxGraph::Ref* r : cl) cfrs.push_back(graph->GetMainChunkFeerate(*r));
                    w.ff_vec(cfrs);
                }
                lean.step(w, "GetCluster");
            }
        } else if (action == 19) {
            if (!st.over_main) {
                uint32_t a = pick_slot();
                uint32_t b = pick_slot();
                auto [am, _at] = lean.exists_in(a);
                auto [bm, _bt] = lean.exists_in(b);
                if (am && bm) {
                    auto ord = graph->CompareMainOrder(get_ref(a), get_ref(b));
                    Wr w;
                    w.u8(17);
                    w.u32(a);
                    w.u32(b);
                    w.u8(strong_ord_u8(ord));
                    w.u32_vec(cluster_slots(a, TxGraph::Level::MAIN));
                    w.u32_vec(cluster_slots(b, TxGraph::Level::MAIN));
                    lean.step(w, "CompareMainOrder");
                } else {
                    FeeFrac cfr = graph->GetMainChunkFeerate(get_ref(a));
                    Wr w;
                    w.u8(16);
                    w.u32(a);
                    w.feefrac(cfr);
                    w.u32_vec(cluster_slots(a, TxGraph::Level::MAIN));
                    lean.step(w, "GetMainChunkFeerate");
                }
            }
        } else if (action == 20) {
            if (!st.over_main) {
                auto [wrefs, wfr] = graph->GetWorstMainChunk();
                Wr w;
                w.u8(18);
                w.u32_vec(refs_to_slots(wrefs));
                w.feefrac(wfr);
                emit_slot_lins(w, TxGraph::Level::MAIN);
                lean.step(w, "GetWorstMainChunk");
            }
        } else if (action == 21) {
            if (st.have_staging && !st.over_main && !st.over_top) {
                auto [md, sd] = graph->GetMainStagingDiagrams();
                Wr w;
                w.u8(19);
                w.ff_vec(md);
                w.ff_vec(sd);
                lean.step(w, "GetMainStagingDiagrams");
            }
        } else if (action == 22) {
            if (bbs.size() < 4 && !st.over_main && (bbs.empty() || in.u8() % 2 == 0)) {
                uint32_t bid = next_bid++;
                auto bb = graph->GetBlockBuilder();
                bbs.push_back(ActiveBB{bid, std::move(bb)});
                Wr w;
                w.u8(21);
                w.u32(bid);
                lean.step(w, "BlockBuilderOpen");
            } else if (!bbs.empty()) {
                size_t idx = in.u8() % bbs.size();
                uint32_t bid = bbs[idx].bid;
                auto ch = bbs[idx].ptr->GetCurrentChunk();
                if (alt) {
                    auto ch2 = bbs[idx].ptr->GetCurrentChunk();
                    if (ch != ch2) {
                        std::fprintf(stderr, "STATEFUL MISMATCH: BlockBuilder GetCurrentChunk not idempotent\n");
                        std::abort();
                    }
                }
                uint8_t bb_act = (in.u8() % 3 == 0) ? 2 : 1;
                Wr w;
                w.u8(22);
                w.u32(bid);
                w.u8(bb_act);
                w.bl(ch.has_value());
                if (ch.has_value()) {
                    w.u32_vec(refs_to_slots(ch->first));
                    w.feefrac(ch->second);
                }
                lean.step(w, "BlockBuilderStep");
                if (bb_act == 1) bbs[idx].ptr->Include();
                else bbs[idx].ptr->Skip();
            }
        } else {
            if (!bbs.empty() && alt) {
                size_t idx = in.u8() % bbs.size();
                uint32_t bid = bbs[idx].bid;
                bbs.erase(bbs.begin() + static_cast<ptrdiff_t>(idx));
                Wr w;
                w.u8(23);
                w.u32(bid);
                lean.step(w, "BlockBuilderClose");
            } else if (!alloc_slots.empty()) {
                uint32_t s = alloc_slots[in.u8() % alloc_slots.size()];
                if (slots[s]) {
                    auto moved = std::make_unique<FuzzRef>(std::move(*slots[s]));
                    slots[s] = std::move(moved);
                }
            }
        }

        graph->SanityCheck();
        if (action >= 14 || (step % 4 == 3)) {
            check_basic(bbs.empty() && (step % 8 == 7));
        }
    }

    for (auto& ab : bbs) {
        Wr w;
        w.u8(23);
        w.u32(ab.bid);
        lean.step(w, "BlockBuilderCloseEnd");
    }
    bbs.clear();

    lean.step_num = 999;
    check_basic(true);
    do_work(lean.status(), 300000);

    LeanStatus final_st = lean.status();
    std::pair<std::vector<FeeFrac>, std::vector<FeeFrac>> stg_diags;
    bool have_stg_diags = false;
    if (final_st.have_staging && !final_st.over_main && !final_st.over_top) {
        stg_diags = graph->GetMainStagingDiagrams();
        have_stg_diags = true;
    }

    Wr main_lins;
    Wr top_lins;

    if (!final_st.over_main) {
        std::vector<uint32_t> main_live;
        for (uint32_t s : alloc_slots) {
            if (lean.exists_in(s).first) main_live.push_back(s);
            auto anc = graph->GetAncestors(get_ref(s), TxGraph::Level::MAIN);
            Wr wa;
            wa.u8(10);
            wa.bl(false);
            wa.u32(s);
            wa.u32_vec(refs_to_slots(anc));
            lean.step(wa, "FinalMainAnc");

            auto des = graph->GetDescendants(get_ref(s), TxGraph::Level::MAIN);
            Wr wd;
            wd.u8(11);
            wd.bl(false);
            wd.u32(s);
            wd.u32_vec(refs_to_slots(des));
            lean.step(wd, "FinalMainDesc");
        }

        auto bb = graph->GetBlockBuilder();
        std::vector<std::pair<std::vector<uint32_t>, FeeFrac>> drained;
        while (auto ch = bb->GetCurrentChunk()) {
            drained.emplace_back(refs_to_slots(ch->first), ch->second);
            bb->Include();
        }
        bb.reset();
        auto [wrefs, wfr] = graph->GetWorstMainChunk();
        Wr wbb;
        wbb.u8(24);
        wbb.u32(static_cast<uint32_t>(drained.size()));
        for (const auto& [ts, fr] : drained) {
            wbb.u32_vec(ts);
            wbb.feefrac(fr);
        }
        wbb.u32_vec(refs_to_slots(wrefs));
        wbb.feefrac(wfr);
        lean.step(wbb, "FinalBlockBuilderDrain");

        Wr wwc;
        wwc.u8(18);
        wwc.u32_vec(refs_to_slots(wrefs));
        wwc.feefrac(wfr);
        emit_slot_lins(wwc, TxGraph::Level::MAIN);
        lean.step(wwc, "FinalWorstMainChunk");

        Wr wo;
        wo.u8(26);
        emit_slot_lins(wo, TxGraph::Level::MAIN);
        std::vector<FeeFrac> cfrs;
        cfrs.push_back(graph->GetMainChunkFeerate(get_ref(0)));
        for (uint32_t s : alloc_slots) cfrs.push_back(graph->GetMainChunkFeerate(get_ref(s)));
        wo.ff_vec(cfrs);
        wo.u32_vec(main_live);
        wo.u32(static_cast<uint32_t>(main_live.size() * main_live.size()));
        for (uint32_t a : main_live) {
            for (uint32_t b : main_live) {
                wo.u8(strong_ord_u8(graph->CompareMainOrder(get_ref(a), get_ref(b))));
            }
        }
        lean.step(wo, "FinalMainOrder");

        emit_slot_lins(main_lins, TxGraph::Level::MAIN);
    }

    if (final_st.have_staging && !final_st.over_top) {
        for (uint32_t s : alloc_slots) {
            auto anc = graph->GetAncestors(get_ref(s), TxGraph::Level::TOP);
            Wr wa;
            wa.u8(10);
            wa.bl(true);
            wa.u32(s);
            wa.u32_vec(refs_to_slots(anc));
            lean.step(wa, "FinalTopAnc");

            auto des = graph->GetDescendants(get_ref(s), TxGraph::Level::TOP);
            Wr wd;
            wd.u8(11);
            wd.bl(true);
            wd.u32(s);
            wd.u32_vec(refs_to_slots(des));
            lean.step(wd, "FinalTopDesc");
        }
        Wr wc;
        wc.u8(27);
        wc.bl(true);
        emit_slot_lins(wc, TxGraph::Level::TOP);
        lean.step(wc, "FinalTopClusters");

        emit_slot_lins(top_lins, TxGraph::Level::TOP);
    }

    if (have_stg_diags) {
        Wr wdg;
        wdg.u8(20);
        wdg.ff_vec(stg_diags.first);
        wdg.ff_vec(stg_diags.second);
        wdg.b.insert(wdg.b.end(), main_lins.b.begin(), main_lins.b.end());
        wdg.b.insert(wdg.b.end(), top_lins.b.begin(), top_lins.b.end());
        lean.step(wdg, "FinalFullDiagrams");
    }

    graph->SanityCheck();
    graph.reset();
    for (auto& sp : slots) sp.reset();
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    fuzz_stateful(in);
    return 0;
}
