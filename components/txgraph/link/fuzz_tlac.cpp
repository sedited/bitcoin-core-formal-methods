#include "../../../tools/fuzz_tlac_common.h"

#include <txgraph.h>
#include <util/feefrac.h>

#include <algorithm>
#include <memory>
#include <span>

namespace {

constexpr size_t MAX_STEPS = 200;

struct VarIdx {
    int nextTx{-1};
    int refAlive{-1};
    int txFee{-1};
    int stgFee{-1};
    int txSize{-1};
    int main{-1};
    int haveStaging{-1};
    int stg{-1};
    int bbActive{-1};
    int bbChunks{-1};
    int bbIdx{-1};
    int lastOp{-1};
    int lastTrimmed{-1};
    int lastDoWorkRet{-1};
    int lastQuery{-1};
};

VarIdx g_v;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    tlac_common::init_model();
    g_v.nextTx = tlac_common::var_index("nextTx");
    g_v.refAlive = tlac_common::var_index("refAlive");
    g_v.txFee = tlac_common::var_index("txFee");
    g_v.stgFee = tlac_common::var_index("stgFee");
    g_v.txSize = tlac_common::var_index("txSize");
    g_v.main = tlac_common::var_index("main");
    g_v.haveStaging = tlac_common::var_index("haveStaging");
    g_v.stg = tlac_common::var_index("stg");
    g_v.bbActive = tlac_common::var_index("bbActive");
    g_v.bbChunks = tlac_common::var_index("bbChunks");
    g_v.bbIdx = tlac_common::var_index("bbIdx");
    g_v.lastOp = tlac_common::var_index("lastOp");
    g_v.lastTrimmed = tlac_common::var_index("lastTrimmed");
    g_v.lastDoWorkRet = tlac_common::var_index("lastDoWorkRet");
    g_v.lastQuery = tlac_common::var_index("lastQuery");
}

std::set<int> read_int_set(tlac_v v)
{
    std::set<int> out;
    for (int64_t x : tlac_common::to_int_set(v)) out.insert(static_cast<int>(x));
    return out;
}

std::vector<int> read_int_seq(tlac_v v)
{
    std::vector<int> out;
    auto vec = tlac_common::to_int_vec(v);
    out.reserve(vec.size());
    for (int64_t x : vec) out.push_back(static_cast<int>(x));
    return out;
}

std::map<int, int64_t> read_tx_i64_map(tlac_v v)
{
    std::map<int, int64_t> out;
    for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
        tlac_v e = 0;
        if (tlac_common::fcn_try_get_int(v, t, &e)) {
            out[t] = tlac_common::as_int(e);
        }
    }
    return out;
}

struct LevelState {
    std::set<int> txs;
    std::map<int, std::set<int>> anc;
};

LevelState read_level(tlac_v v)
{
    using namespace tlac_common;
    LevelState ls;
    ls.txs = read_int_set(rec_get(v, "txs"));
    tlac_v v_anc = rec_get(v, "anc");
    for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
        tlac_v a = 0;
        if (fcn_try_get_int(v_anc, t, &a)) {
            ls.anc[t] = read_int_set(a);
        }
    }
    return ls;
}

struct ChunkModel {
    std::vector<int> txs;
    int64_t fee{0};
    int32_t sz{0};
};

std::vector<ChunkModel> read_bb_chunks(tlac_v v)
{
    using namespace tlac_common;
    std::vector<ChunkModel> out;
    size_t n = tlac_v_len(v);
    out.reserve(n);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v item = fcn_get_int(v, static_cast<int64_t>(i));
        ChunkModel cm;
        cm.txs = read_int_seq(rec_get(item, "txs"));
        cm.fee = rec_int(item, "fee");
        cm.sz = static_cast<int32_t>(rec_int(item, "sz"));
        out.push_back(std::move(cm));
    }
    return out;
}

std::vector<FeeFrac> read_diag(tlac_v v)
{
    using namespace tlac_common;
    std::vector<FeeFrac> out;
    size_t n = tlac_v_len(v);
    out.reserve(n);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v item = fcn_get_int(v, static_cast<int64_t>(i));
        out.emplace_back(rec_int(item, "fee"), static_cast<int32_t>(rec_int(item, "sz")));
    }
    return out;
}

struct QueryModel {
    bool valid{false};
    uint32_t mainCount{0};
    uint32_t topCount{0};
    bool mainOver{false};
    bool topOver{false};
    uint32_t distinctMain{0};
    uint32_t distinctTop{0};
    bool memZero{true};
    bool diagValid{false};
    std::string diagCmp;
    std::vector<FeeFrac> mainDiag;
    std::vector<FeeFrac> stgDiag;
    std::vector<int> worstTxs;
    int64_t worstFee{0};
    int32_t worstSize{0};
    std::map<int, std::set<int>> mainDesc, topDesc;
    std::map<int, std::set<int>> mainAncU, mainDescU, topAncU, topDescU;
    std::map<int, std::vector<int>> mainLin, topLin;
    std::map<int, std::pair<int64_t, int32_t>> mainChunk;
};

std::map<int, std::set<int>> read_set_fcn(tlac_v v, int lo)
{
    std::map<int, std::set<int>> out;
    for (int k = lo; k <= TXGRAPH_MAX_TX; ++k) out[k] = read_int_set(tlac_common::fcn_get_int(v, k));
    return out;
}

QueryModel read_query(tlac_v v)
{
    using namespace tlac_common;
    QueryModel q;
    q.valid = rec_bool(v, "valid");
    if (!q.valid) return q;
    q.mainCount = static_cast<uint32_t>(rec_int(v, "mainCount"));
    q.topCount = static_cast<uint32_t>(rec_int(v, "topCount"));
    q.mainOver = rec_bool(v, "mainOver");
    q.topOver = rec_bool(v, "topOver");
    q.distinctMain = static_cast<uint32_t>(rec_int(v, "distinctMain"));
    q.distinctTop = static_cast<uint32_t>(rec_int(v, "distinctTop"));
    q.memZero = rec_bool(v, "memZero");
    q.diagValid = rec_bool(v, "diagValid");
    if (q.diagValid) {
        q.diagCmp = rec_str(v, "diagCmp");
        q.mainDiag = read_diag(rec_get(v, "mainDiag"));
        q.stgDiag = read_diag(rec_get(v, "stgDiag"));
    }
    q.worstTxs = read_int_seq(rec_get(v, "worstTxs"));
    q.worstFee = rec_int(v, "worstFee");
    q.worstSize = static_cast<int32_t>(rec_int(v, "worstSize"));
    q.mainDesc = read_set_fcn(rec_get(v, "mainDesc"), 1);
    q.topDesc = read_set_fcn(rec_get(v, "topDesc"), 1);
    q.mainAncU = read_set_fcn(rec_get(v, "mainAncU"), 0);
    q.mainDescU = read_set_fcn(rec_get(v, "mainDescU"), 0);
    q.topAncU = read_set_fcn(rec_get(v, "topAncU"), 0);
    q.topDescU = read_set_fcn(rec_get(v, "topDescU"), 0);
    for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
        q.mainLin[t] = read_int_seq(fcn_get_int(rec_get(v, "mainLin"), t));
        q.topLin[t] = read_int_seq(fcn_get_int(rec_get(v, "topLin"), t));
        tlac_v c = fcn_get_int(rec_get(v, "mainChunk"), t);
        q.mainChunk[t] = {rec_int(c, "fee"), static_cast<int32_t>(rec_int(c, "sz"))};
    }
    return q;
}

struct ModelState {
    int nextTx{1};
    std::set<int> refAlive;
    std::map<int, int64_t> txFee;
    std::map<int, int64_t> stgFee;
    std::map<int, int64_t> txSize;
    LevelState main;
    bool haveStaging{false};
    LevelState stg;
    bool bbActive{false};
    std::vector<ChunkModel> bbChunks;
    size_t bbIdx{1};
    std::string lastOp;
    int64_t lastOpA{0};
    int64_t lastOpB{0};
    std::set<int> lastTrimmed;
    bool lastDoWorkRet{false};
    QueryModel lastQuery;
};

ModelState read_model_state(bool want_query = false)
{
    using namespace tlac_common;
    ModelState ms;
    ms.nextTx = as_i32(cur_var(g_v.nextTx));
    ms.refAlive = read_int_set(cur_var(g_v.refAlive));
    ms.txFee = read_tx_i64_map(cur_var(g_v.txFee));
    ms.stgFee = read_tx_i64_map(cur_var(g_v.stgFee));
    ms.txSize = read_tx_i64_map(cur_var(g_v.txSize));
    ms.main = read_level(cur_var(g_v.main));
    ms.haveStaging = as_bool(cur_var(g_v.haveStaging));
    ms.stg = read_level(cur_var(g_v.stg));
    ms.bbActive = as_bool(cur_var(g_v.bbActive));
    if (ms.bbActive) {
        ms.bbChunks = read_bb_chunks(cur_var(g_v.bbChunks));
    }
    ms.bbIdx = static_cast<size_t>(as_int(cur_var(g_v.bbIdx)));
    tlac_v lo = cur_var(g_v.lastOp);
    ms.lastOp = rec_str(lo, "op");
    ms.lastOpA = rec_int(lo, "a");
    ms.lastOpB = rec_int(lo, "b");
    ms.lastTrimmed = read_int_set(cur_var(g_v.lastTrimmed));
    ms.lastDoWorkRet = as_bool(cur_var(g_v.lastDoWorkRet));
    if (want_query) {
        ms.lastQuery = read_query(cur_var(g_v.lastQuery));
    }
    return ms;
}

struct TestRef final : public TxGraph::Ref {
    int id{0};
    explicit TestRef(int id_in = 0) noexcept : id(id_in) {}
};

int ref_id(const TxGraph::Ref* r)
{
    if (!r) std::abort();
    return static_cast<const TestRef*>(r)->id;
}

struct Session {
    int next_tx{1};
    std::vector<std::unique_ptr<TestRef>> refs;
    std::unique_ptr<TxGraph> graph;
    std::unique_ptr<TxGraph::BlockBuilder> bb;
    ModelState prev;
    bool abort_on_mismatch{true};
    uint64_t reported{0};

    void clear_graph()
    {
        bb.reset();
        graph.reset();
        refs.clear();
    }

    ~Session()
    {
        clear_graph();
    }

    const TestRef& get_ref(int id) const
    {
        if (id >= 1 && id <= TXGRAPH_MAX_TX && refs[static_cast<size_t>(id)]) {
            return *refs[static_cast<size_t>(id)];
        }
        return *refs[0];
    }

    std::set<int> alive_refs() const
    {
        std::set<int> out;
        for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
            if (refs[static_cast<size_t>(t)]) out.insert(t);
        }
        return out;
    }

    std::vector<const TxGraph::Ref*> build_span() const
    {
        std::vector<const TxGraph::Ref*> out;
        out.push_back(refs[0].get());
        for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
            if (refs[static_cast<size_t>(t)]) {
                out.push_back(refs[static_cast<size_t>(t)].get());
                out.push_back(refs[static_cast<size_t>(t)].get());
            }
        }
        return out;
    }
};

bool report_mismatch(Session& s, const char* act, const std::string& msg)
{
    if (s.reported < 5) {
        ++s.reported;
        return tlac_common::mismatch(s.abort_on_mismatch, "txgraph mismatch (%s): %s", act, msg.c_str());
    }
    if (s.abort_on_mismatch) std::abort();
    return false;
}

bool check_step_state(Session& s, const ModelState& cur, const char* act)
{
    s.graph->SanityCheck();
    if (s.graph->HaveStaging() != cur.haveStaging) {
        return report_mismatch(s, act, "HaveStaging mismatch");
    }
    if ((s.bb != nullptr) != cur.bbActive) {
        return report_mismatch(s, act, "bbActive mismatch");
    }
    if (s.next_tx != cur.nextTx) {
        return report_mismatch(s, act, "nextTx mismatch");
    }
    if (s.alive_refs() != cur.refAlive) {
        return report_mismatch(s, act, "refAlive mismatch");
    }
    return true;
}

std::string ord_str(std::partial_ordering o)
{
    if (std::is_lt(o)) return "lt";
    if (std::is_eq(o)) return "eq";
    if (std::is_gt(o)) return "gt";
    return "unord";
}

bool check_diagrams(Session& s, const std::vector<FeeFrac>& core_m, const std::vector<FeeFrac>& core_s,
                    const std::vector<FeeFrac>& tla_m, const std::vector<FeeFrac>& tla_s,
                    const std::string& tla_cmp, const char* act)
{
    for (size_t i = 1; i < core_m.size(); ++i) {
        if (ByRatio{core_m[i]} > ByRatio{core_m[i - 1]}) {
            return report_mismatch(s, act, "GetMainStagingDiagrams main not monotone");
        }
    }
    for (size_t i = 1; i < core_s.size(); ++i) {
        if (ByRatio{core_s[i]} > ByRatio{core_s[i - 1]}) {
            return report_mismatch(s, act, "GetMainStagingDiagrams staging not monotone");
        }
    }
    std::map<std::pair<int64_t, int32_t>, int> diff_m, diff_s;
    for (const auto& f : tla_m) ++diff_m[{f.fee, f.size}];
    for (const auto& f : core_m) {
        auto it = diff_m.find({f.fee, f.size});
        if (it == diff_m.end() || it->second == 0) {
            return report_mismatch(s, act, "GetMainStagingDiagrams main chunk missing from model diagram");
        }
        if (--it->second == 0) diff_m.erase(it);
    }
    for (const auto& f : tla_s) ++diff_s[{f.fee, f.size}];
    for (const auto& f : core_s) {
        auto it = diff_s.find({f.fee, f.size});
        if (it == diff_s.end() || it->second == 0) {
            return report_mismatch(s, act, "GetMainStagingDiagrams staging chunk missing from model diagram");
        }
        if (--it->second == 0) diff_s.erase(it);
    }
    if (diff_m != diff_s) {
        return report_mismatch(s, act, "GetMainStagingDiagrams excluded-cluster multiset mismatch");
    }
    if (ord_str(CompareChunks(core_m, core_s)) != tla_cmp) {
        return report_mismatch(s, act, "CompareChunks(GetMainStagingDiagrams) mismatch");
    }
    if (ord_str(CompareChunks(tla_m, tla_s)) != tla_cmp) {
        return report_mismatch(s, act, "CompareChunks(model diagrams) mismatch");
    }
    return true;
}

std::vector<int> sorted_ids(const std::vector<TxGraph::Ref*>& refs)
{
    std::vector<int> ids;
    ids.reserve(refs.size());
    for (TxGraph::Ref* r : refs) ids.push_back(ref_id(r));
    std::sort(ids.begin(), ids.end());
    return ids;
}

std::vector<int> as_vec(const std::set<int>& s)
{
    return {s.begin(), s.end()};
}

bool check_level_queries(Session& s, const QueryModel& q, TxGraph::Level level, const char* act)
{
    bool main = level == TxGraph::Level::MAIN;
    const char* ln = main ? "MAIN" : "TOP";
    const auto& desc = main ? q.mainDesc : q.topDesc;
    const auto& ancu = main ? q.mainAncU : q.topAncU;
    const auto& descu = main ? q.mainDescU : q.topDescU;
    const auto& lin = main ? q.mainLin : q.topLin;
    for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
        if (!s.refs[static_cast<size_t>(t)]) continue;
        if (sorted_ids(s.graph->GetDescendants(s.get_ref(t), level)) != as_vec(desc.at(t))) {
            return report_mismatch(s, act, std::string("GetDescendants(") + ln + ", " + std::to_string(t) + ") mismatch");
        }
        std::vector<int> cl;
        for (TxGraph::Ref* r : s.graph->GetCluster(s.get_ref(t), level)) cl.push_back(ref_id(r));
        if (cl != lin.at(t)) {
            return report_mismatch(s, act, std::string("GetCluster(") + ln + ", " + std::to_string(t) + ") mismatch");
        }
    }
    for (int k = 0; k <= TXGRAPH_MAX_TX; ++k) {
        std::vector<const TxGraph::Ref*> sp;
        sp.push_back(s.refs[0].get());
        for (int t = 1; t <= k; ++t) {
            if (!s.refs[static_cast<size_t>(t)]) continue;
            sp.push_back(s.refs[static_cast<size_t>(t)].get());
            sp.push_back(s.refs[static_cast<size_t>(t)].get());
        }
        if (sorted_ids(s.graph->GetAncestorsUnion(sp, level)) != as_vec(ancu.at(k))) {
            return report_mismatch(s, act, std::string("GetAncestorsUnion(") + ln + ", 1.." + std::to_string(k) + ") mismatch");
        }
        if (sorted_ids(s.graph->GetDescendantsUnion(sp, level)) != as_vec(descu.at(k))) {
            return report_mismatch(s, act, std::string("GetDescendantsUnion(") + ln + ", 1.." + std::to_string(k) + ") mismatch");
        }
    }
    return true;
}

bool check_query(Session& s, const ModelState& cur, const char* act)
{
    const auto& q = cur.lastQuery;
    if (!q.valid) return report_mismatch(s, act, "lastQuery not valid after ActQuery");
    bool main_over = s.graph->IsOversized(TxGraph::Level::MAIN);
    bool top_over = s.graph->IsOversized(TxGraph::Level::TOP);
    if (main_over != q.mainOver) {
        return report_mismatch(s, act, "IsOversized(MAIN) mismatch");
    }
    if (top_over != q.topOver) {
        return report_mismatch(s, act, "IsOversized(TOP) mismatch");
    }
    uint32_t main_cnt = s.graph->GetTransactionCount(TxGraph::Level::MAIN);
    uint32_t top_cnt = s.graph->GetTransactionCount(TxGraph::Level::TOP);
    if (main_cnt != q.mainCount) {
        return report_mismatch(s, act, "GetTransactionCount(MAIN) mismatch");
    }
    if (top_cnt != q.topCount) {
        return report_mismatch(s, act, "GetTransactionCount(TOP) mismatch");
    }
    const LevelState& top_lvl = cur.haveStaging ? cur.stg : cur.main;
    for (int t = 1; t <= TXGRAPH_MAX_TX; ++t) {
        bool em = s.graph->Exists(s.get_ref(t), TxGraph::Level::MAIN);
        bool et = s.graph->Exists(s.get_ref(t), TxGraph::Level::TOP);
        bool exp_m = cur.main.txs.count(t) > 0;
        bool exp_t = top_lvl.txs.count(t) > 0;
        if (em != exp_m || et != exp_t) {
            return report_mismatch(s, act, "Exists(" + std::to_string(t) + ") mismatch");
        }
        FeePerWeight fr = s.graph->GetIndividualFeerate(s.get_ref(t));
        FeePerWeight exp_fr{0, 0};
        if (exp_m) {
            exp_fr = FeePerWeight{cur.txFee.at(t), static_cast<int32_t>(cur.txSize.at(t))};
        } else if (cur.haveStaging && exp_t) {
            exp_fr = FeePerWeight{cur.stgFee.at(t), static_cast<int32_t>(cur.txSize.at(t))};
        }
        if (fr.fee != exp_fr.fee || fr.size != exp_fr.size) {
            return report_mismatch(s, act, "GetIndividualFeerate(" + std::to_string(t) + ") mismatch");
        }
    }
    bool mem_zero = (s.graph->GetMainMemoryUsage() == 0);
    if (mem_zero != q.memZero) {
        return report_mismatch(s, act, "GetMainMemoryUsage()==0 mismatch");
    }
    auto sp = s.build_span();
    if (!main_over) {
        uint32_t dm = s.graph->CountDistinctClusters(sp, TxGraph::Level::MAIN);
        if (dm != q.distinctMain) {
            return report_mismatch(s, act, "CountDistinctClusters(MAIN) mismatch");
        }
        for (int t : cur.main.txs) {
            if (sorted_ids(s.graph->GetAncestors(s.get_ref(t), TxGraph::Level::MAIN)) != as_vec(cur.main.anc.at(t))) {
                return report_mismatch(s, act, "GetAncestors(MAIN, " + std::to_string(t) + ") mismatch");
            }
        }
        if (!check_level_queries(s, q, TxGraph::Level::MAIN, act)) return false;
        auto [wrefs, wfr] = s.graph->GetWorstMainChunk();
        std::vector<int> wids;
        wids.reserve(wrefs.size());
        for (TxGraph::Ref* r : wrefs) wids.push_back(ref_id(r));
        if (wids != q.worstTxs || wfr.fee != q.worstFee || wfr.size != q.worstSize) {
            return report_mismatch(s, act, "GetWorstMainChunk mismatch");
        }
        for (int t : cur.main.txs) {
            auto cfr = s.graph->GetMainChunkFeerate(s.get_ref(t));
            if (cfr.fee != q.mainChunk.at(t).first || cfr.size != q.mainChunk.at(t).second) {
                return report_mismatch(s, act, "GetMainChunkFeerate(" + std::to_string(t) + ") mismatch");
            }
        }
    }
    if (!top_over) {
        uint32_t dt = s.graph->CountDistinctClusters(sp, TxGraph::Level::TOP);
        if (dt != q.distinctTop) {
            return report_mismatch(s, act, "CountDistinctClusters(TOP) mismatch");
        }
        for (int t : top_lvl.txs) {
            if (sorted_ids(s.graph->GetAncestors(s.get_ref(t), TxGraph::Level::TOP)) != as_vec(top_lvl.anc.at(t))) {
                return report_mismatch(s, act, "GetAncestors(TOP, " + std::to_string(t) + ") mismatch");
            }
        }
        if (!check_level_queries(s, q, TxGraph::Level::TOP, act)) return false;
    }
    if (q.diagValid) {
        auto [core_m_diag, core_s_diag] = s.graph->GetMainStagingDiagrams();
        if (!check_diagrams(s, core_m_diag, core_s_diag, q.mainDiag, q.stgDiag, q.diagCmp, act)) {
            return false;
        }
    }
    s.graph->SanityCheck();
    return true;
}

bool check_bb_open_order(Session& s, const ModelState& cur, const char* act)
{
    std::vector<int> model_order;
    for (const auto& c : cur.bbChunks) {
        for (int t : c.txs) {
            model_order.push_back(t);
            auto cfr = s.graph->GetMainChunkFeerate(s.get_ref(t));
            if (cfr.fee != c.fee || cfr.size != c.sz) {
                return report_mismatch(s, act, "GetMainChunkFeerate vs bbChunks mismatch");
            }
        }
    }
    for (size_t i = 0; i < model_order.size(); ++i) {
        for (size_t j = i + 1; j < model_order.size(); ++j) {
            if (s.graph->CompareMainOrder(s.get_ref(model_order[i]), s.get_ref(model_order[j])) >= 0) {
                return report_mismatch(s, act, "CompareMainOrder vs bbChunks mismatch");
            }
        }
    }
    return true;
}

bool check_bb_current_chunk(Session& s, const ModelState& cur, const char* act)
{
    auto ch = s.bb->GetCurrentChunk();
    if (cur.bbIdx > cur.bbChunks.size()) {
        if (ch.has_value()) {
            return report_mismatch(s, act, "BBGetChunk expected NONE, got chunk");
        }
        return true;
    }
    const auto& exp = cur.bbChunks[cur.bbIdx - 1];
    if (!ch.has_value()) {
        return report_mismatch(s, act, "BBGetChunk expected chunk, got NONE");
    }
    std::vector<int> ids;
    ids.reserve(ch->first.size());
    for (TxGraph::Ref* r : ch->first) ids.push_back(ref_id(r));
    if (ids != exp.txs || ch->second.fee != exp.fee || ch->second.size != exp.sz) {
        return report_mismatch(s, act, "BBGetChunk content mismatch");
    }
    return true;
}

bool reset_session(Session& s)
{
    s.clear_graph();
    s.next_tx = 1;
    s.refs.resize(static_cast<size_t>(TXGRAPH_MAX_TX + 1));
    s.refs[0] = std::make_unique<TestRef>(0);
    auto fallback = [](const TxGraph::Ref& a, const TxGraph::Ref& b) noexcept {
        return static_cast<const TestRef&>(a).id <=> static_cast<const TestRef&>(b).id;
    };
    s.graph = MakeTxGraph(TXGRAPH_MAX_CLUSTER_COUNT, TXGRAPH_MAX_CLUSTER_SIZE, 1000000ULL, fallback);
    if (!s.graph) std::abort();
    s.prev = read_model_state();
    return check_step_state(s, s.prev, "Init");
}

bool apply_step(Session& s, const char* act_name)
{
    std::string act = act_name ? act_name : "";
    ModelState cur = read_model_state(act == "ActQuery");
    bool ok = true;

    if (act == "ActAddTx") {
        int tid = s.prev.nextTx;
        int64_t fee = cur.txFee.at(tid);
        int32_t sz = static_cast<int32_t>(cur.txSize.at(tid));
        s.refs[static_cast<size_t>(tid)] = std::make_unique<TestRef>(tid);
        s.next_tx = std::max(s.next_tx, tid + 1);
        s.graph->AddTransaction(*s.refs[static_cast<size_t>(tid)], FeePerWeight{fee, sz});
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActAddDep") {
        if (cur.lastOp != "add_dep") std::abort();
        int p = static_cast<int>(cur.lastOpA);
        int c = static_cast<int>(cur.lastOpB);
        s.graph->AddDependency(s.get_ref(p), s.get_ref(c));
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActRemoveTx") {
        if (cur.lastOp != "remove_tx") std::abort();
        int t = static_cast<int>(cur.lastOpA);
        s.graph->RemoveTransaction(s.get_ref(t));
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActDestroyRef") {
        int t = 0;
        for (int a : s.prev.refAlive) {
            if (cur.refAlive.count(a) == 0) {
                t = a;
                break;
            }
        }
        if (t == 0) std::abort();
        s.refs[static_cast<size_t>(t)].reset();
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActSetFee") {
        if (cur.lastOp != "set_fee") std::abort();
        int t = static_cast<int>(cur.lastOpA);
        int64_t fee = cur.lastOpB;
        s.graph->SetTransactionFee(s.get_ref(t), fee);
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActStartStaging") {
        s.graph->StartStaging();
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActCommitStaging") {
        s.graph->CommitStaging();
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActAbortStaging") {
        s.graph->AbortStaging();
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActTrim") {
        auto rem = s.graph->Trim();
        std::set<int> ids;
        for (TxGraph::Ref* r : rem) ids.insert(ref_id(r));
        if (ids != cur.lastTrimmed) {
            ok = report_mismatch(s, act_name, "lastTrimmed mismatch");
        } else {
            ok = check_step_state(s, cur, act_name);
        }
    } else if (act == "ActDoWork") {
        if (cur.lastOp != "dowork") std::abort();
        uint64_t cost = (cur.lastOpA != 0) ? 1000000ULL : 0ULL;
        bool ret = s.graph->DoWork(cost);
        if (ret != cur.lastDoWorkRet) {
            ok = report_mismatch(s, act_name, "lastDoWorkRet mismatch");
        } else {
            ok = check_step_state(s, cur, act_name);
        }
    } else if (act == "ActBBOpen") {
        s.bb = s.graph->GetBlockBuilder();
        if (!s.bb) std::abort();
        ok = check_step_state(s, cur, act_name) && check_bb_open_order(s, cur, act_name);
    } else if (act == "ActBBGetChunk") {
        ok = check_step_state(s, cur, act_name) && check_bb_current_chunk(s, cur, act_name);
    } else if (act == "ActBBInclude") {
        s.bb->Include();
        ok = check_step_state(s, cur, act_name) && check_bb_current_chunk(s, cur, act_name);
    } else if (act == "ActBBSkip") {
        s.bb->Skip();
        ok = check_step_state(s, cur, act_name) && check_bb_current_chunk(s, cur, act_name);
    } else if (act == "ActBBClose") {
        s.bb.reset();
        ok = check_step_state(s, cur, act_name);
    } else if (act == "ActQuery") {
        ok = check_step_state(s, cur, act_name) && check_query(s, cur, act_name);
    } else {
        std::fprintf(stderr, "txgraph unknown action: %s\n", act.c_str());
        std::abort();
    }

    s.prev = std::move(cur);
    return ok;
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
