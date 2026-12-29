#include "../../../tools/fuzz_tlac_common.h"

#include <txgraph.h>
#include <util/feefrac.h>

#include <array>
#include <memory>

namespace {

constexpr size_t MAX_STEPS = 200;

struct VarIdx {
    int mainDirty{-1};
    int mainAcc{-1};
    int haveStaging{-1};
    int stgConflictRemoved{-1};
    int stgDirty{-1};
    int stgAcc{-1};
    int lastMainRelin{-1};
    int lastStgRelin{-1};
    int lastDoWorkRet{-1};
};

VarIdx g_v;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    tlac_common::init_model();
    g_v.mainDirty = tlac_common::var_index("mainDirty");
    g_v.mainAcc = tlac_common::var_index("mainAcc");
    g_v.haveStaging = tlac_common::var_index("haveStaging");
    g_v.stgConflictRemoved = tlac_common::var_index("stgConflictRemoved");
    g_v.stgDirty = tlac_common::var_index("stgDirty");
    g_v.stgAcc = tlac_common::var_index("stgAcc");
    g_v.lastMainRelin = tlac_common::var_index("lastMainRelin");
    g_v.lastStgRelin = tlac_common::var_index("lastStgRelin");
    g_v.lastDoWorkRet = tlac_common::var_index("lastDoWorkRet");
}

struct TestRef final : public TxGraph::Ref {
    int id{0};
    int cid{0};
    TestRef(int id_in, int cid_in) noexcept : id(id_in), cid(cid_in) {}
};

struct RelinGraph {
    std::array<int, 3> calls{0, 0, 0};
    std::array<bool, 3> fee_alt{false, false, false};
    std::vector<std::unique_ptr<TestRef>> refs;
    std::unique_ptr<TxGraph> graph;

    RelinGraph()
    {
        auto fallback = [this](const TxGraph::Ref& a, const TxGraph::Ref& b) noexcept {
            const auto& ra = static_cast<const TestRef&>(a);
            const auto& rb = static_cast<const TestRef&>(b);
            if (ra.cid == rb.cid && ra.cid >= 0 && ra.cid < 3) {
                ++calls[static_cast<size_t>(ra.cid)];
            }
            return ra.id <=> rb.id;
        };
        graph = MakeTxGraph(8, 100, 100ULL, fallback);
        if (!graph) std::abort();

        refs.resize(8);
        refs[1] = std::make_unique<TestRef>(1, 0);
        refs[2] = std::make_unique<TestRef>(2, 0);
        refs[3] = std::make_unique<TestRef>(3, 1);
        refs[4] = std::make_unique<TestRef>(4, 1);
        refs[5] = std::make_unique<TestRef>(5, 2);
        refs[6] = std::make_unique<TestRef>(6, 2);
        refs[7] = std::make_unique<TestRef>(7, 2);

        graph->AddTransaction(*refs[1], FeePerWeight{1, 10});
        graph->AddTransaction(*refs[2], FeePerWeight{5, 10});
        graph->AddDependency(*refs[1], *refs[2]);

        graph->AddTransaction(*refs[3], FeePerWeight{2, 10});
        graph->AddTransaction(*refs[4], FeePerWeight{9, 10});
        graph->AddDependency(*refs[3], *refs[4]);

        graph->AddTransaction(*refs[5], FeePerWeight{3, 10});
        graph->AddTransaction(*refs[6], FeePerWeight{13, 10});
        graph->AddTransaction(*refs[7], FeePerWeight{4, 10});
        graph->AddDependency(*refs[5], *refs[6]);
        graph->AddDependency(*refs[6], *refs[7]);

        graph->StartStaging();
        graph->AbortStaging();
        calls.fill(0);
    }

    ~RelinGraph()
    {
        graph.reset();
        refs.clear();
    }

    void toggle_cluster_fee(int cid)
    {
        fee_alt[static_cast<size_t>(cid)] = !fee_alt[static_cast<size_t>(cid)];
        bool alt = fee_alt[static_cast<size_t>(cid)];
        if (cid == 0) {
            graph->SetTransactionFee(*refs[2], alt ? 6 : 5);
        } else if (cid == 1) {
            graph->SetTransactionFee(*refs[4], alt ? 10 : 9);
        } else {
            graph->SetTransactionFee(*refs[6], alt ? 14 : 13);
        }
    }

    std::string apply_act(const std::string& act)
    {
        calls.fill(0);
        if (act == "ActDoWorkProbe") return graph->DoWork(0) ? "true" : "false";
        if (act == "ActDoWorkPartial") return graph->DoWork(100) ? "true" : "false";
        if (act == "ActDoWorkFull") return graph->DoWork(1000000) ? "true" : "false";
        if (act == "ActDirtyAll") {
            toggle_cluster_fee(0);
            toggle_cluster_fee(1);
            toggle_cluster_fee(2);
            return "none";
        }
        if (act == "ActDirtyOne") {
            toggle_cluster_fee(0);
            return "none";
        }
        if (act == "ActStartStaging") {
            graph->StartStaging();
            return "none";
        }
        if (act == "ActRemoveConflict") {
            graph->RemoveTransaction(*refs[7]);
            return "none";
        }
        if (act == "ActGetMainStagingDiagrams") {
            (void)graph->GetMainStagingDiagrams();
            return "none";
        }
        if (act == "ActAbortStaging") {
            graph->AbortStaging();
            return "none";
        }
        std::fprintf(stderr, "txgraph relin unknown action: %s\n", act.c_str());
        std::abort();
    }
};

struct Session {
    std::unique_ptr<RelinGraph> rg;
    std::vector<std::string> history;
    bool abort_on_mismatch{true};
    uint64_t reported{0};
};

bool report_mismatch(Session& s, const char* act, const std::string& msg)
{
    if (s.reported < 5) {
        ++s.reported;
        return tlac_common::mismatch(s.abort_on_mismatch, "txgraph relin mismatch (%s): %s", act, msg.c_str());
    }
    if (s.abort_on_mismatch) std::abort();
    return false;
}

bool check_state(Session& s, const std::string& dowork_ret, const char* act)
{
    s.rg->graph->SanityCheck();
    if (s.rg->calls[0] % 2 != 0 || s.rg->calls[1] % 2 != 0) {
        return report_mismatch(s, act, "unexpected odd call count");
    }
    int main_relin = s.rg->calls[0] / 2 + s.rg->calls[1] / 2 + s.rg->calls[2] / 2;
    int stg_relin = s.rg->calls[2] % 2;
    bool have_stg = s.rg->graph->HaveStaging();

    RelinGraph probe1;
    for (const auto& h : s.history) (void)probe1.apply_act(h);
    bool stg_conflict_removed = (have_stg && !probe1.graph->Exists(*probe1.refs[7], TxGraph::Level::TOP));

    RelinGraph probe1b;
    for (const auto& h : s.history) (void)probe1b.apply_act(h);
    if (!probe1b.graph->HaveStaging()) probe1b.graph->StartStaging();
    probe1b.calls.fill(0);
    (void)probe1b.graph->GetMainStagingDiagrams();
    int main_dirty = probe1b.calls[0] / 2 + probe1b.calls[1] / 2 + probe1b.calls[2] / 2;
    int stg_dirty = have_stg ? (probe1b.calls[2] % 2) : 0;
    int stg_acc = 0;
    if (have_stg && stg_conflict_removed && stg_dirty == 0) {
        probe1b.graph->CommitStaging();
        probe1b.calls.fill(0);
        (void)probe1b.graph->DoWork(1000000);
        stg_acc = (probe1b.calls[2] > 0) ? 1 : 0;
    }

    RelinGraph probe2;
    for (const auto& h : s.history) (void)probe2.apply_act(h);
    if (probe2.graph->HaveStaging()) probe2.graph->AbortStaging();
    probe2.calls.fill(0);
    (void)probe2.graph->DoWork(1000000);
    int full_main = probe2.calls[0] / 2 + probe2.calls[1] / 2 + probe2.calls[2] / 2;
    int main_acc = full_main - 2 * main_dirty;

    using namespace tlac_common;
    bool exp_stg = as_bool(cur_var(g_v.haveStaging));
    bool exp_conf = as_bool(cur_var(g_v.stgConflictRemoved));
    int exp_md = as_i32(cur_var(g_v.mainDirty));
    int exp_ma = as_i32(cur_var(g_v.mainAcc));
    int exp_sd = as_i32(cur_var(g_v.stgDirty));
    int exp_sa = as_i32(cur_var(g_v.stgAcc));
    int exp_mr = as_i32(cur_var(g_v.lastMainRelin));
    int exp_sr = as_i32(cur_var(g_v.lastStgRelin));
    std::string exp_dw = as_str(cur_var(g_v.lastDoWorkRet));

    if (have_stg != exp_stg || stg_conflict_removed != exp_conf ||
        main_dirty != exp_md || main_acc != exp_ma ||
        stg_dirty != exp_sd || stg_acc != exp_sa ||
        main_relin != exp_mr || stg_relin != exp_sr || dowork_ret != exp_dw) {
        return report_mismatch(s, act, "relinearize observation mismatch");
    }
    return true;
}

bool reset_session(Session& s)
{
    s.history.clear();
    s.rg = std::make_unique<RelinGraph>();
    return check_state(s, "none", "Init");
}

bool apply_step(Session& s, const char* act_name)
{
    std::string act = act_name ? act_name : "";
    std::string ret = s.rg->apply_act(act);
    s.history.push_back(act);
    return check_state(s, ret, act_name);
}

int run_bfs_mode()
{
    Session s;
    s.abort_on_mismatch = false;
    return tlac_common::run_bfs(
        [&](size_t) { return reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); });
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 2) return 0;
    Session s;
    s.abort_on_mismatch = true;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) { reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
