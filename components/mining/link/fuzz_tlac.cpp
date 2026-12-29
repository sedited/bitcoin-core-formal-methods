#include "../../../tools/fuzz_tlac_common.h"

#include <chain.h>
#include <consensus/amount.h>
#include <interfaces/mining.h>
#include <node/kernel_notifications.h>
#include <node/miner.h>
#include <node/mining_types.h>
#include <pow.h>
#include <primitives/block.h>
#include <script/script.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <util/signalinterrupt.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <condition_variable>
#include <deque>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <queue>
#include <thread>
#include <tuple>
#include <unordered_map>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"mining_fuzz_tlac"};
};

namespace {

using interfaces::BlockTemplate;
using interfaces::Mining;
using SteadyTime = std::chrono::steady_clock::time_point;

constexpr int MAX_SLOTS{8};
constexpr size_t MAX_FUZZ_STEPS{16};

struct VarIdx {
    int tip{-1}, fees{-1}, sd{-1}, impl{-1}, srv{-1}, prev{-1}, tfee{-1};
    int intr{-1}, cap{-1}, subd{-1}, calls{-1}, intrM{-1};
    int wpc{-1}, wk{-1}, wt{-1}, wfm{-1}, wtip{-1}, wblk{-1}, wtc{-1}, wres{-1}, wnew{-1};
    int discC{-1};
    int settled{-1};
};

VarIdx g_v;
int g_nvars = 0;

void init_model_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    tlac_common::init_model();
    g_nvars = tlac_fuzz_nvars();
    g_v.tip = tlac_common::var_index("tip");
    g_v.fees = tlac_common::var_index("fees");
    g_v.sd = tlac_common::var_index("sd");
    g_v.impl = tlac_common::var_index("impl");
    g_v.srv = tlac_common::var_index("srv");
    g_v.prev = tlac_common::var_index("prev");
    g_v.tfee = tlac_common::var_index("tfee");
    g_v.intr = tlac_common::var_index("intr");
    g_v.cap = tlac_common::var_index("cap");
    g_v.subd = tlac_common::var_index("subd");
    g_v.calls = tlac_common::var_index("calls");
    g_v.intrM = tlac_common::var_index("intrM");
    g_v.wpc = tlac_common::var_index("wpc");
    g_v.wk = tlac_common::var_index("wk");
    g_v.wt = tlac_common::var_index("wt");
    g_v.wfm = tlac_common::var_index("wfm");
    g_v.wtip = tlac_common::var_index("wtip");
    g_v.wblk = tlac_common::var_index("wblk");
    g_v.wtc = tlac_common::var_index("wtc");
    g_v.wres = tlac_common::var_index("wres");
    g_v.wnew = tlac_common::var_index("wnew");
    g_v.discC = tlac_common::var_index("discC");
    g_v.settled = tlac_common::var_index("settled");
}

struct TmplObs {
    int slot{0};
    int prev{0};
    int tfee{0};
    int subd{0};
    int calls{0};
    auto operator<=>(const TmplObs&) const = default;
    bool operator==(const TmplObs&) const = default;
};

struct WorkerObs {
    std::string res;
    int blk{0};
    int tc{0};
    std::string kind;
    int slot{0};
    std::string fee_mode;
    int start_tip{0};
    auto operator<=>(const WorkerObs&) const = default;
    bool operator==(const WorkerObs&) const = default;
};

struct ObsState {
    int tip{0};
    int fees{0};
    int shut{0};
    std::vector<TmplObs> tmpls;
    std::vector<WorkerObs> workers;
    auto operator<=>(const ObsState&) const = default;
    bool operator==(const ObsState&) const = default;
};

struct EnvEvent {
    std::string kind;
    int w{0};
    std::string call_kind;
    int slot{0};
    std::string fee_mode;
    auto operator<=>(const EnvEvent&) const = default;
    bool operator==(const EnvEvent&) const = default;
};

struct RawModelState {
    int tip{1};
    int fees{0};
    std::string sd;
    int discC{0};
    bool settled{false};
    std::vector<std::string> impl;
    std::vector<std::string> srv;
    std::vector<int> prev;
    std::vector<int> tfee;
    std::vector<bool> intr;
    std::vector<bool> cap;
    std::vector<bool> subd;
    std::vector<int> calls;
    bool intrM0{false};
    std::vector<std::string> wpc;
    std::vector<std::string> wk;
    std::vector<int> wt;
    std::vector<std::string> wfm;
    std::vector<int> wtip;
    std::vector<bool> wblk;
    std::vector<bool> wtc;
    std::vector<std::string> wres;
    std::vector<int> wnew;
};

RawModelState read_raw_state(const tlac_v* vs)
{
    using namespace tlac_common;
    RawModelState s;
    s.tip = as_i32(vs[g_v.tip]);
    s.fees = as_i32(vs[g_v.fees]);
    s.sd = as_str(vs[g_v.sd]);
    s.discC = as_i32(vs[g_v.discC]);
    s.settled = as_bool(vs[g_v.settled]);
    size_t nt = tlac_v_len(vs[g_v.impl]);
    s.impl.resize(nt);
    s.srv.resize(nt);
    s.prev.resize(nt);
    s.tfee.resize(nt);
    s.intr.resize(nt);
    s.cap.resize(nt);
    s.subd.resize(nt);
    s.calls.resize(nt);
    for (size_t i = 0; i < nt; ++i) {
        int64_t k = static_cast<int64_t>(i + 1);
        s.impl[i] = fcn_str_at(vs[g_v.impl], k);
        s.srv[i] = fcn_str_at(vs[g_v.srv], k);
        s.prev[i] = static_cast<int>(fcn_int_at(vs[g_v.prev], k));
        s.tfee[i] = static_cast<int>(fcn_int_at(vs[g_v.tfee], k));
        s.intr[i] = fcn_bool_at(vs[g_v.intr], k);
        s.cap[i] = fcn_bool_at(vs[g_v.cap], k);
        s.subd[i] = fcn_bool_at(vs[g_v.subd], k);
        s.calls[i] = static_cast<int>(fcn_int_at(vs[g_v.calls], k));
    }
    s.intrM0 = fcn_bool_at(vs[g_v.intrM], 1);
    size_t nw = tlac_v_len(vs[g_v.wpc]);
    s.wpc.resize(nw);
    s.wk.resize(nw);
    s.wt.resize(nw);
    s.wfm.resize(nw);
    s.wtip.resize(nw);
    s.wblk.resize(nw);
    s.wtc.resize(nw);
    s.wres.resize(nw);
    s.wnew.resize(nw);
    for (size_t i = 0; i < nw; ++i) {
        int64_t k = static_cast<int64_t>(i + 1);
        s.wpc[i] = fcn_str_at(vs[g_v.wpc], k);
        s.wk[i] = fcn_str_at(vs[g_v.wk], k);
        s.wt[i] = static_cast<int>(fcn_int_at(vs[g_v.wt], k));
        s.wfm[i] = fcn_str_at(vs[g_v.wfm], k);
        s.wtip[i] = static_cast<int>(fcn_int_at(vs[g_v.wtip], k));
        s.wblk[i] = fcn_bool_at(vs[g_v.wblk], k);
        s.wtc[i] = fcn_bool_at(vs[g_v.wtc], k);
        s.wres[i] = fcn_str_at(vs[g_v.wres], k);
        s.wnew[i] = static_cast<int>(fcn_int_at(vs[g_v.wnew], k));
    }
    return s;
}

ObsState model_obs(const RawModelState& s, int base)
{
    ObsState o;
    o.tip = base + s.tip - 1;
    o.fees = s.fees;
    o.shut = (s.sd != "run") ? 1 : 0;
    for (size_t t = 0; t < s.impl.size(); ++t) {
        if (s.impl[t] == "live") {
            o.tmpls.push_back({static_cast<int>(t + 1), base + s.prev[t] - 1, s.tfee[t], s.subd[t] ? 1 : 0, s.calls[t]});
        }
    }
    for (size_t w = 0; w < s.wpc.size(); ++w) {
        const std::string& k = s.wk[w];
        int wt_ = s.wt[w];
        const std::string& fm = s.wfm[w];
        int wtip_ = (k == "waittip" && s.wtip[w] > 0) ? (base + s.wtip[w] - 1) : 0;
        if (s.wpc[w] != "idle") {
            o.workers.push_back({"busy", s.wblk[w] ? 1 : 0, s.wtc[w] ? 1 : 0, k, wt_, fm, wtip_});
            continue;
        }
        const std::string& r = s.wres[w];
        int n = s.wnew[w];
        std::string res;
        if (r == "none") {
            res = "none";
        } else if (r.rfind("null", 0) == 0) {
            res = "null";
        } else if (k == "next" || k == "create") {
            res = n ? ("tmpl " + std::to_string(n) + " " + std::to_string(base + s.prev[n - 1] - 1)) : "tmpl 0";
        } else if (k == "waittip") {
            res = "tip";
        } else {
            res = r;
        }
        o.workers.push_back({res, 0, s.wtc[w] ? 1 : 0, k, wt_, fm, wtip_});
    }
    return o;
}

std::vector<int> model_probe(const RawModelState& s)
{
    std::vector<int> out;
    out.push_back(s.intrM0 ? 1 : 0);
    for (size_t t = 0; t < s.impl.size(); ++t) {
        if (s.impl[t] == "live") out.push_back(s.intr[t] ? 1 : 0);
    }
    return out;
}

bool is_env_action(const std::string& act)
{
    return act == "IssueL" || act == "NewTipL" || act == "FeeRiseL" ||
           act == "EvIntrWL" || act == "EvIntrML" || act == "EvDropL" || act == "SdSignalL";
}

void append_state_sig(const tlac_v* vs, std::string& out)
{
    out.clear();
    for (int i = 0; i < g_nvars; ++i) {
        out += tlac_common::format_val(vs[i]);
        out.push_back('\x1f');
    }
}

struct GraphData {
    std::unordered_map<std::string, int> sig_to_id;
    std::vector<RawModelState> states;
    std::vector<std::vector<std::pair<int, std::string>>> edges;
    std::string scratch_sig;
    int init_id{-1};
    int cur_id{-1};

    int intern(const tlac_v* vs)
    {
        append_state_sig(vs, scratch_sig);
        auto it = sig_to_id.find(scratch_sig);
        if (it != sig_to_id.end()) return it->second;
        int id = static_cast<int>(states.size());
        sig_to_id.emplace(scratch_sig, id);
        states.push_back(read_raw_state(vs));
        edges.emplace_back();
        return id;
    }
};

int graph_reset_cb(void* raw, size_t)
{
    auto* g = static_cast<GraphData*>(raw);
    std::array<tlac_v, 48> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    int id = g->intern(vs.data());
    if (g->init_id < 0) g->init_id = id;
    g->cur_id = id;
    return TLAC_BFS_CB_OK;
}

int graph_step_cb(void* raw, const char* act_name, size_t, size_t)
{
    auto* g = static_cast<GraphData*>(raw);
    std::array<tlac_v, 48> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    int nxt = g->intern(vs.data());
    std::string lab = act_name ? act_name : "";
    auto& adj = g->edges[g->cur_id];
    std::pair<int, std::string> e{nxt, lab};
    if (std::find(adj.begin(), adj.end(), e) == adj.end()) {
        adj.push_back(std::move(e));
    }
    g->cur_id = nxt;
    return TLAC_BFS_CB_OK;
}

struct MacroModel {
    GraphData g;
    int nw{1};
    std::map<int, std::vector<int>> reach_memo;
    std::set<int> macro_states;
    std::map<std::pair<int, EnvEvent>, std::set<int>> macro_succ;
    std::map<int, std::vector<EnvEvent>> macro_out;
    std::set<std::pair<int, EnvEvent>> all_macro_edges;

    const std::vector<int>& internal_reach(int sid)
    {
        auto it = reach_memo.find(sid);
        if (it != reach_memo.end()) return it->second;
        std::set<int> seen{sid};
        std::vector<int> todo{sid};
        while (!todo.empty()) {
            int x = todo.back();
            todo.pop_back();
            for (const auto& [y, lab] : g.edges[x]) {
                if (!is_env_action(lab) && seen.insert(y).second) {
                    todo.push_back(y);
                }
            }
        }
        return reach_memo[sid] = std::vector<int>(seen.begin(), seen.end());
    }

    std::set<int> closure(const std::set<int>& sids)
    {
        std::set<int> out;
        for (int sid : sids) {
            for (int y : internal_reach(sid)) {
                if (g.states[y].settled) out.insert(y);
            }
        }
        return out;
    }

    std::vector<std::pair<EnvEvent, int>> events(int sid) const
    {
        const RawModelState& s = g.states[sid];
        std::vector<std::pair<EnvEvent, int>> out;
        for (const auto& [y, lab] : g.edges[sid]) {
            if (!is_env_action(lab)) continue;
            const RawModelState& t2 = g.states[y];
            if (lab == "NewTipL") {
                out.push_back({{"tip", 0, "", 0, ""}, y});
            } else if (lab == "FeeRiseL") {
                out.push_back({{"fee", 0, "", 0, ""}, y});
            } else if (lab == "EvIntrML") {
                out.push_back({{"intrm", 0, "", 0, ""}, y});
            } else if (lab == "SdSignalL") {
                out.push_back({{"shutdown", 0, "", 0, ""}, y});
            } else if (lab == "EvDropL") {
                for (size_t t = 0; t < s.cap.size(); ++t) {
                    if (s.cap[t] && !t2.cap[t]) {
                        out.push_back({{"drop", 0, "", static_cast<int>(t + 1), ""}, y});
                    }
                }
            } else if (lab == "EvIntrWL") {
                std::vector<int> ch;
                for (size_t t = 0; t < s.intr.size(); ++t) {
                    if (t2.intr[t] && !s.intr[t]) ch.push_back(static_cast<int>(t + 1));
                }
                if (ch.empty()) {
                    for (size_t t = 0; t < s.intr.size(); ++t) {
                        if (s.intr[t] && s.impl[t] == "live") ch.push_back(static_cast<int>(t + 1));
                    }
                }
                for (int slot : ch) out.push_back({{"intrw", 0, "", slot, ""}, y});
            } else if (lab == "IssueL") {
                for (int w = 0; w < nw; ++w) {
                    if (s.wpc[w] == "idle" && t2.wpc[w] == "q") {
                        const std::string& k = t2.wk[w];
                        out.push_back({{"issue", w, k, t2.wt[w], (k == "next") ? t2.wfm[w] : "max"}, y});
                    }
                }
            }
        }
        return out;
    }

    void build()
    {
        g.sig_to_id.reserve(65536);
        tlac_bfs_opts opts{};
        opts.cover_all_edges = TLAC_BFS_MIN_EDGE_COVER;
        tlac_bfs_stats st{};
        int rc = tlac_bfs_replay(&opts, graph_reset_cb, graph_step_cb, &g, &st);
        if (rc != TLAC_OK || g.init_id < 0) std::abort();
        nw = static_cast<int>(g.states[g.init_id].wpc.size());

        std::set<int> start = closure({g.init_id});
        std::vector<int> todo(start.begin(), start.end());
        macro_states = start;
        while (!todo.empty()) {
            int x = todo.back();
            todo.pop_back();
            for (const auto& [ev, y] : events(x)) {
                all_macro_edges.insert({x, ev});
                auto& dst = macro_succ[{x, ev}];
                for (int z : closure({y})) {
                    dst.insert(z);
                    if (macro_states.insert(z).second) todo.push_back(z);
                }
            }
        }
        for (const auto& [x, ev] : all_macro_edges) {
            macro_out[x].push_back(ev);
        }
        for (auto& [_, evs] : macro_out) {
            std::sort(evs.begin(), evs.end());
            evs.erase(std::unique(evs.begin(), evs.end()), evs.end());
        }
    }

    std::optional<EnvEvent> plan(const std::set<int>& frontier, const std::set<std::pair<int, EnvEvent>>& covered) const
    {
        std::set<int> seen(frontier.begin(), frontier.end());
        std::queue<int> todo;
        for (int x : frontier) todo.push(x);
        std::map<int, std::pair<int, EnvEvent>> parent;
        while (!todo.empty()) {
            int x = todo.front();
            todo.pop();
            auto oit = macro_out.find(x);
            if (oit == macro_out.end()) continue;
            for (const auto& ev : oit->second) {
                if (covered.count({x, ev}) == 0) {
                    EnvEvent first = ev;
                    int cur = x;
                    while (frontier.count(cur) == 0) {
                        auto pit = parent.find(cur);
                        if (pit == parent.end()) std::abort();
                        cur = pit->second.first;
                        first = pit->second.second;
                    }
                    return first;
                }
                auto sit = macro_succ.find({x, ev});
                if (sit == macro_succ.end()) continue;
                for (int z : sit->second) {
                    if (seen.insert(z).second) {
                        parent[z] = {x, ev};
                        todo.push(z);
                    }
                }
            }
        }
        return std::nullopt;
    }
};

struct Worker {
    std::thread thread;
    std::function<std::string()> job;
    std::string kind{"none"};
    int slot{0};
    std::string fee_mode{"max"};
    int start_tip{0};
    int new_slot{0};
    bool tc{false};
    bool busy{false};
    bool quit{false};
    std::string result{"none"};
};

struct Spendable {
    CTransactionRef tx;
    uint32_t vout;
    int height;
};

struct CoreHarness {
    std::unique_ptr<TestChain100Setup> setup;
    std::string mut;
    CScript script;
    std::mutex mu;
    std::condition_variable cv;
    SteadyTime last_change;
    std::unique_ptr<Mining> mining;
    std::array<std::unique_ptr<BlockTemplate>, MAX_SLOTS> slots;
    std::array<bool, MAX_SLOTS> cap{};
    std::array<bool, MAX_SLOTS> subd{};
    int next_slot{1};
    int mined_fee_txs{0};
    bool is_shutdown{false};
    std::vector<Worker> workers;
    std::deque<Spendable> spendable;
    size_t next_coinbase{0};
    std::vector<CTransactionRef> pending_fee_txs;

    CoreHarness(int n_workers, const std::string& mut_in)
        : mut(mut_in), workers(static_cast<size_t>(n_workers))
    {
        TestOpts opts;
        opts.setup_net = false;
        opts.extra_args = {"-nodebuglogfile"};
        setup = std::make_unique<TestChain100Setup>(ChainType::REGTEST, opts);
        script = CScript() << ToByteVector(setup->coinbaseKey.GetPubKey()) << OP_CHECKSIG;
        for (size_t i = 0; i < workers.size(); ++i) {
            workers[i].thread = std::thread([this, i] { RunWorker(i); });
        }
    }

    ~CoreHarness()
    {
        End();
        {
            std::lock_guard lock{mu};
            for (auto& w : workers) w.quit = true;
            cv.notify_all();
        }
        for (auto& w : workers) {
            if (w.thread.joinable()) w.thread.join();
        }
        for (auto& s : slots) s.reset();
        mining.reset();
        setup.reset();
    }

    void RunWorker(size_t idx)
    {
        std::unique_lock lock{mu};
        while (true) {
            cv.wait(lock, [&] { return workers[idx].quit || workers[idx].job; });
            if (workers[idx].quit) return;
            auto fn = std::move(workers[idx].job);
            workers[idx].job = nullptr;
            int my_slot = workers[idx].slot;
            lock.unlock();
            std::string r = fn();
            lock.lock();
            workers[idx].result = std::move(r);
            workers[idx].busy = false;
            if (my_slot >= 1 && my_slot < MAX_SLOTS && !cap[my_slot]) {
                bool still_used = false;
                for (const auto& w : workers) {
                    if (w.busy && w.slot == my_slot) still_used = true;
                }
                if (!still_used) slots[my_slot].reset();
            }
            last_change = std::chrono::steady_clock::now();
            cv.notify_all();
        }
    }

    ChainstateManager& Chainman() { return *Assert(setup->m_node.chainman); }

    int TipHeight()
    {
        LOCK(::cs_main);
        return Chainman().ActiveChain().Height();
    }

    uint256 TipHash()
    {
        LOCK(::cs_main);
        return Chainman().ActiveChain().Tip()->GetBlockHash();
    }

    int HeightOf(const uint256& hash)
    {
        LOCK(::cs_main);
        const CBlockIndex* index = Chainman().m_blockman.LookupBlockIndex(hash);
        return index ? index->nHeight : -1;
    }

    int AssignSlot(std::unique_ptr<BlockTemplate> t)
    {
        std::lock_guard lock{mu};
        int s = next_slot++;
        if (s >= MAX_SLOTS) return -1;
        slots[s] = std::move(t);
        cap[s] = true;
        return s;
    }

    std::string Describe(int slot)
    {
        if (slot < 0) return "overflow";
        return "tmpl " + std::to_string(slot) + " " + std::to_string(HeightOf(slots[slot]->getBlockHeader().hashPrevBlock));
    }

    void End()
    {
        auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds{10};
        while (true) {
            std::vector<std::pair<std::string, int>> busy;
            {
                std::lock_guard lock{mu};
                for (const auto& w : workers) {
                    if (w.busy) busy.emplace_back(w.kind, w.slot);
                }
            }
            if (busy.empty()) break;
            if (std::chrono::steady_clock::now() > deadline) std::abort();
            for (const auto& [kind, slot] : busy) {
                if (kind == "next" && slot >= 1 && slot < MAX_SLOTS && slots[slot]) slots[slot]->interruptWait();
                if (mining) mining->interrupt();
            }
            if (setup->m_node.notifications) {
                LOCK(setup->m_node.notifications->m_tip_block_mutex);
                setup->m_node.notifications->m_tip_block_cv.notify_all();
            }
            std::unique_lock lock{mu};
            cv.wait_for(lock, std::chrono::milliseconds{20});
        }
        for (auto& w : workers) {
            w.result = "none";
            w.kind = "none";
            w.slot = 0;
            w.fee_mode = "max";
            w.start_tip = 0;
            w.new_slot = 0;
            w.tc = false;
        }
    }

    void SyncClock()
    {
        int64_t next_time = 0;
        {
            LOCK(::cs_main);
            const CBlockIndex* tip = Chainman().ActiveChain().Tip();
            next_time = std::max(tip->GetBlockTime(), tip->GetMedianTimePast() + 1);
        }
        setup->m_clock.set(std::chrono::seconds{next_time});
    }

    int Reset()
    {
        End();
        if (is_shutdown) {
            (void)setup->m_node.shutdown_signal->reset();
            is_shutdown = false;
        }
        for (auto& s : slots) s.reset();
        cap.fill(false);
        subd.fill(false);
        mining.reset();
        next_slot = 1;
        mined_fee_txs = 0;
        std::vector<CMutableTransaction> txs;
        for (const auto& tx : pending_fee_txs) {
            if (setup->m_node.mempool->exists(tx->GetHash())) txs.emplace_back(*tx);
        }
        SyncClock();
        setup->CreateAndProcessBlock(txs, script);
        int h = TipHeight();
        for (const auto& tx : pending_fee_txs) spendable.push_back({tx, 0, h});
        pending_fee_txs.clear();
        Assert(setup->m_node.mempool->size() == 0);
        mining = interfaces::MakeMining(setup->m_node, false);
        auto t = mining->createNewBlock({}, false);
        Assert(t);
        AssignSlot(std::move(t));
        return h;
    }

    void Fee()
    {
        Spendable in;
        if (!spendable.empty()) {
            in = spendable.front();
            spendable.pop_front();
        } else {
            in = {setup->m_coinbase_txns.at(next_coinbase), 0, static_cast<int>(next_coinbase) + 1};
            ++next_coinbase;
        }
        CAmount value = in.tx->vout[in.vout].nValue;
        auto mtx = setup->CreateValidMempoolTransaction(in.tx, in.vout, in.height, setup->coinbaseKey, script, value - 10000);
        auto tx = MakeTransactionRef(mtx);
        Assert(setup->m_node.mempool->exists(tx->GetHash()));
        pending_fee_txs.push_back(tx);
    }

    void Tip()
    {
        SyncClock();
        setup->CreateAndProcessBlock({}, script);
    }

    void Drop(int slot)
    {
        if (mut == "drop_drop") return;
        std::lock_guard lock{mu};
        if (slot < 1 || slot >= MAX_SLOTS) return;
        cap[slot] = false;
        bool busy = false;
        for (const auto& w : workers) {
            if (w.busy && w.slot == slot) busy = true;
        }
        if (!busy) slots[slot].reset();
    }

    void Shutdown()
    {
        is_shutdown = true;
        if (mut == "drop_shutdown") return;
        (void)(*setup->m_node.shutdown_signal)();
        if (setup->m_node.notifications) {
            LOCK(setup->m_node.notifications->m_tip_block_mutex);
            setup->m_node.notifications->m_tip_block_cv.notify_all();
        }
        std::lock_guard lock{mu};
        for (int s = 1; s < next_slot && s < MAX_SLOTS; ++s) {
            cap[s] = false;
            bool busy = false;
            for (const auto& w : workers) {
                if (w.busy && w.slot == s) busy = true;
            }
            if (!busy) slots[s].reset();
        }
    }

    void IntrW(int slot)
    {
        if (mut == "drop_intrw") return;
        if (slot >= 1 && slot < MAX_SLOTS && slots[slot]) slots[slot]->interruptWait();
    }

    void IntrM()
    {
        if (mining) mining->interrupt();
    }

    void Issue(int w, const std::string& kind, int slot, const std::string& fee)
    {
        Worker& wk = workers.at(static_cast<size_t>(w));
        std::function<std::string()> fn;
        int start_tip = 0;
        if (kind == "create") {
            fn = [this, w] {
                auto t = mining->createNewBlock({});
                if (!t) return std::string{"null"};
                int ns = AssignSlot(std::move(t));
                {
                    std::lock_guard lock{mu};
                    workers[w].new_slot = ns > 0 ? ns : 0;
                }
                return Describe(ns);
            };
        } else if (kind == "next") {
            BlockTemplate* t = slots.at(slot).get();
            int old_prev_h = HeightOf(t->getBlockHeader().hashPrevBlock);
            node::BlockWaitOptions options;
            if (fee == "one") options.fee_threshold = 1;
            fn = [this, w, t, options, old_prev_h] {
                auto n = t->waitNext(options);
                if (!n) return std::string{"null"};
                int new_prev_h = HeightOf(n->getBlockHeader().hashPrevBlock);
                int ns = AssignSlot(std::move(n));
                {
                    std::lock_guard lock{mu};
                    workers[w].new_slot = ns > 0 ? ns : 0;
                    workers[w].tc = (new_prev_h != old_prev_h);
                }
                return Describe(ns);
            };
        } else if (kind == "waittip") {
            uint256 current;
            {
                LOCK(::cs_main);
                current = Chainman().ActiveChain().Tip()->GetBlockHash();
                start_tip = Chainman().ActiveChain().Height();
            }
            fn = [this, current] {
                auto r = mining->waitTipChanged(current);
                if (!r) return std::string{"null"};
                return std::string{"tip"};
            };
        } else if (kind == "get") {
            BlockTemplate* t = slots.at(slot).get();
            fn = [t] {
                CBlockHeader hdr = t->getBlockHeader();
                CBlock blk = t->getBlock();
                (void)t->getTxFees();
                (void)t->getTxSigops();
                (void)t->getCoinbaseTx();
                (void)t->getCoinbaseMerklePath();
                return (blk.hashPrevBlock == hdr.hashPrevBlock) ? std::string{"got"} : std::string{"err"};
            };
        } else if (kind == "check") {
            auto tmp = mining->createNewBlock({}, false);
            CBlock blk = tmp ? tmp->getBlock() : CBlock{};
            if (!blk.vtx.empty()) {
                node::AddMerkleRootAndCoinbase(blk, blk.vtx[0], blk.nVersion, blk.nTime, 0);
            }
            fn = [this, blk] {
                if (mut == "bad_check") return std::string{"err"};
                std::string reason, debug;
                node::BlockCheckOptions copts;
                copts.check_pow = false;
                copts.check_merkle_root = true;
                bool ok = mining->checkBlock(blk, copts, reason, debug);
                return ok ? std::string{"checked"} : std::string{"err"};
            };
        } else if (kind == "submit") {
            BlockTemplate* t = slots.at(slot).get();
            int n_fee_txs = static_cast<int>(t->getTxFees().size());
            CBlock block = t->getBlock();
            CTransactionRef coinbase = block.vtx[0];
            uint32_t nonce = 0;
            while (true) {
                CBlock copy = block;
                node::AddMerkleRootAndCoinbase(copy, coinbase, block.nVersion, block.nTime, nonce);
                if (CheckProofOfWork(copy.GetHash(), copy.nBits, Chainman().GetConsensus())) break;
                ++nonce;
            }
            uint32_t version = static_cast<uint32_t>(block.nVersion);
            uint32_t time = block.nTime;
            fn = [this, t, slot, n_fee_txs, coinbase, version, time, nonce] {
                std::string reason, debug;
                bool ok = t->submitSolution(version, time, nonce, coinbase, reason, debug);
                if (ok) {
                    std::lock_guard lock{mu};
                    if (slot >= 1 && slot < MAX_SLOTS) subd[slot] = true;
                    mined_fee_txs += n_fee_txs;
                }
                return std::string{ok ? "acc" : "rej"};
            };
        } else {
            std::abort();
        }
        std::lock_guard lock{mu};
        wk.kind = kind;
        wk.slot = slot;
        wk.fee_mode = (kind == "next") ? fee : "max";
        wk.start_tip = start_tip;
        wk.new_slot = 0;
        wk.tc = false;
        wk.busy = true;
        wk.result = "none";
        wk.job = std::move(fn);
        last_change = std::chrono::steady_clock::now();
        cv.notify_all();
    }

    void ApplyEvent(const EnvEvent& ev)
    {
        if (ev.kind == "tip") Tip();
        else if (ev.kind == "fee") Fee();
        else if (ev.kind == "intrw") IntrW(ev.slot);
        else if (ev.kind == "intrm") IntrM();
        else if (ev.kind == "drop") Drop(ev.slot);
        else if (ev.kind == "shutdown") Shutdown();
        else if (ev.kind == "issue") Issue(ev.w, ev.call_kind, ev.slot, ev.fee_mode);
        else std::abort();
    }

    ObsState SettleAndObserve(int quiet_ms, bool wait_all_idle)
    {
        std::unique_lock lock{mu};
        auto start = std::chrono::steady_clock::now();
        auto quiet = std::chrono::milliseconds{quiet_ms};
        auto max_wait = std::chrono::milliseconds{wait_all_idle ? 2000 : quiet_ms + 300};
        while (true) {
            bool any_fast_busy = false;
            bool any_busy = false;
            for (const auto& w : workers) {
                if (w.busy) {
                    any_busy = true;
                    if (w.kind != "next" && w.kind != "waittip") any_fast_busy = true;
                }
            }
            if (!any_busy) break;
            auto now = std::chrono::steady_clock::now();
            if (!any_fast_busy && !wait_all_idle) {
                auto since = std::max(last_change, start);
                if (now - since >= quiet) break;
                cv.wait_until(lock, since + quiet);
            } else {
                if (now - start >= max_wait) break;
                cv.wait_for(lock, std::chrono::milliseconds{10});
            }
        }
        int ns = next_slot;
        auto subd_snap = subd;
        int mined_fees_snap = mined_fee_txs;
        std::array<int, MAX_SLOTS> calls_snap{};
        struct WSnap {
            bool busy;
            std::string res;
            std::string kind;
            int slot;
            std::string fee_mode;
            int start_tip;
            bool tc;
        };
        std::vector<WSnap> wsnaps;
        wsnaps.reserve(workers.size());
        for (const auto& w : workers) {
            if (w.busy && w.slot >= 1 && w.slot < MAX_SLOTS) ++calls_snap[w.slot];
            wsnaps.push_back({w.busy, w.busy ? std::string{"busy"} : w.result, w.kind, w.slot, w.fee_mode, w.start_tip, w.tc});
        }
        std::array<bool, MAX_SLOTS> live_snap{};
        for (int s = 1; s < ns && s < MAX_SLOTS; ++s) {
            live_snap[s] = (slots[s] != nullptr);
        }
        lock.unlock();

        int total_fees = static_cast<int>(setup->m_node.mempool->size()) + mined_fees_snap;
        ObsState o;
        o.tip = TipHeight();
        o.fees = total_fees;
        o.shut = is_shutdown ? 1 : 0;
        for (int s = 1; s < ns && s < MAX_SLOTS; ++s) {
            if (!live_snap[s]) continue;
            int prev_h = HeightOf(slots[s]->getBlockHeader().hashPrevBlock);
            o.tmpls.push_back({s, prev_h, static_cast<int>(slots[s]->getTxFees().size()), subd_snap[s] ? 1 : 0, calls_snap[s]});
        }
        for (const auto& w : wsnaps) {
            o.workers.push_back({w.res, w.busy ? 1 : 0, w.tc ? 1 : 0, w.kind, w.slot, w.fee_mode, w.start_tip});
        }
        return o;
    }

    std::vector<int> Probe()
    {
        std::vector<int> out;
        auto r = mining->waitTipChanged(TipHash(), MillisecondsDouble{0});
        out.push_back(r ? 0 : 1);
        for (int s = 1; s < next_slot && s < MAX_SLOTS; ++s) {
            if (!slots[s]) continue;
            auto n = slots[s]->waitNext({.timeout = MillisecondsDouble{0}, .fee_threshold = 0});
            out.push_back(n ? 0 : 1);
        }
        return out;
    }
};

MacroModel* g_model = nullptr;
CoreHarness* g_core = nullptr;

void ensure_runtime()
{
    init_model_once();
    if (!g_model) {
        g_model = new MacroModel();
        g_model->build();
    }
    if (!g_core) {
        g_core = new CoreHarness(g_model->nw, tlac_common::env_str("MINING_LINK_MUT"));
    }
}

int settle_ms_for(const EnvEvent& ev, bool has_busy_one)
{
    if (ev.kind == "fee" && has_busy_one) return 1300;
    if (ev.kind == "issue" && ev.call_kind == "next" && ev.fee_mode == "one") return 1200;
    if (ev.kind == "shutdown") return 150;
    if (ev.kind == "tip" || ev.kind == "intrw" || ev.kind == "intrm") return 100;
    return 60;
}

int run_bfs_mode()
{
    size_t max_mismatches = tlac_common::env_size("TLAC_BFS_MAX_MISMATCHES", 1);
    size_t edge_cap = tlac_common::env_size("TLAC_BFS_MAX_EDGES", 0);

    auto t0 = std::chrono::steady_clock::now();
    std::set<std::pair<int, EnvEvent>> covered;
    size_t behaviours = 0;
    size_t steps = 0;
    size_t mismatches = 0;
    size_t max_depth = 0;
    uint64_t rng = 1;
    auto next_rand = [&]() -> uint64_t {
        rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
        return rng >> 33;
    };

    size_t target = g_model->all_macro_edges.size();
    if (edge_cap > 0 && edge_cap < target) target = edge_cap;
    while (covered.size() < target && mismatches < max_mismatches) {

        int base = g_core->Reset();
        std::set<int> frontier = g_model->closure({g_model->g.init_id});
        std::set<int> busy_one;
        bool bad = false;
        size_t depth = 0;
        std::optional<ObsState> last_ro;

        while (true) {
            std::map<EnvEvent, std::vector<std::pair<int, int>>> cand;
            for (int x : frontier) {
                for (const auto& [ev, y] : g_model->events(x)) {
                    cand[ev].push_back({x, y});
                }
            }
            if (cand.empty()) break;

            std::optional<EnvEvent> planned = g_model->plan(frontier, covered);
            EnvEvent chosen;
            if (planned && cand.count(*planned)) {
                chosen = *planned;
            } else {
                auto it = cand.begin();
                std::advance(it, next_rand() % cand.size());
                chosen = it->first;
            }
            for (const auto& [x, _] : cand[chosen]) covered.insert({x, chosen});

            bool had_busy_one = !busy_one.empty();
            if (chosen.kind == "issue" && chosen.call_kind == "next" && chosen.fee_mode == "one") {
                busy_one.insert(chosen.w);
            }
            g_core->ApplyEvent(chosen);
            int qms = settle_ms_for(chosen, had_busy_one || !busy_one.empty());
            bool expect_all_idle = (chosen.kind == "shutdown");
            ObsState ro = g_core->SettleAndObserve(qms, expect_all_idle);
            last_ro = ro;
            busy_one.clear();
            for (size_t w = 0; w < ro.workers.size(); ++w) {
                if (ro.workers[w].res == "busy" && ro.workers[w].kind == "next" && ro.workers[w].fee_mode == "one") {
                    busy_one.insert(static_cast<int>(w));
                }
            }

            std::set<int> raw_succ;
            for (const auto& [_, y] : cand[chosen]) raw_succ.insert(y);
            std::set<int> succ = g_model->closure(raw_succ);
            std::set<int> nxt;
            for (int y : succ) {
                if (model_obs(g_model->g.states[y], base) == ro) nxt.insert(y);
            }
            ++steps;
            ++depth;
            if (depth > max_depth) max_depth = depth;
            if (nxt.empty()) {
                bad = true;
                if (mismatches < 3) {
                    std::fprintf(stderr, "mining mismatch on %s (slot=%d kind=%s): core tip=%d shut=%d tmpls=%zu\n",
                                 chosen.kind.c_str(), chosen.slot, chosen.call_kind.c_str(),
                                 ro.tip, ro.shut, ro.tmpls.size());
                }
                break;
            }
            frontier = std::move(nxt);
        }

        if (!bad && last_ro && last_ro->shut == 0) {
            bool any_busy = false;
            for (const auto& w : last_ro->workers) {
                if (w.res == "busy") any_busy = true;
            }
            if (!any_busy) {
                std::vector<int> pr = g_core->Probe();
                bool ok = false;
                for (int x : frontier) {
                    if (model_probe(g_model->g.states[x]) == pr) {
                        ok = true;
                        break;
                    }
                }
                if (!ok) {
                    bad = true;
                    if (mismatches < 3) std::fprintf(stderr, "mining mismatch on interrupt probe\n");
                }
            }
        }
        g_core->End();
        ++behaviours;
        if (bad) ++mismatches;
    }

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    tlac_bfs_stats st{};
    st.states = g_model->g.states.size();
    st.edges = g_model->all_macro_edges.size();
    st.behaviours = behaviours;
    st.max_depth_reached = max_depth;
    st.truncated = (covered.size() < g_model->all_macro_edges.size() && mismatches == 0) ? 1 : 0;
    delete g_core;
    g_core = nullptr;
    return tlac_common::print_bfs_summary(st, steps, mismatches, TLAC_OK, secs);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 1) return 0;
    int base = g_core->Reset();
    std::set<int> frontier = g_model->closure({g_model->g.init_id});
    std::set<int> busy_one;
    size_t nsteps = std::min(size, MAX_FUZZ_STEPS);
    for (size_t step = 0; step < nsteps; ++step) {
        std::map<EnvEvent, std::vector<std::pair<int, int>>> cand;
        for (int x : frontier) {
            for (const auto& [ev, y] : g_model->events(x)) {
                cand[ev].push_back({x, y});
            }
        }
        if (cand.empty()) break;
        auto it = cand.begin();
        std::advance(it, data[step] % cand.size());
        EnvEvent chosen = it->first;
        bool had_busy_one = !busy_one.empty();
        if (chosen.kind == "issue" && chosen.call_kind == "next" && chosen.fee_mode == "one") {
            busy_one.insert(chosen.w);
        }
        g_core->ApplyEvent(chosen);
        int qms = settle_ms_for(chosen, had_busy_one || !busy_one.empty());
        ObsState ro = g_core->SettleAndObserve(qms, chosen.kind == "shutdown");
        busy_one.clear();
        for (size_t w = 0; w < ro.workers.size(); ++w) {
            if (ro.workers[w].res == "busy" && ro.workers[w].kind == "next" && ro.workers[w].fee_mode == "one") {
                busy_one.insert(static_cast<int>(w));
            }
        }
        std::set<int> raw_succ;
        for (const auto& [_, y] : cand[chosen]) raw_succ.insert(y);
        std::set<int> succ = g_model->closure(raw_succ);
        std::set<int> nxt;
        for (int y : succ) {
            if (model_obs(g_model->g.states[y], base) == ro) nxt.insert(y);
        }
        if (nxt.empty()) {
            std::fprintf(stderr, "mining fuzz mismatch on %s\n", chosen.kind.c_str());
            std::abort();
        }
        frontier = std::move(nxt);
    }
    g_core->End();
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(ensure_runtime, run_bfs_mode, run_fuzz_one)
