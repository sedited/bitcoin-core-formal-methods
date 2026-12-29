#include "../../../tools/fuzz_tlac_common.h"
#include "pb_cfg.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <memory>
#include <optional>

#include <net.h>
#include <netaddress.h>
#include <primitives/transaction.h>
#include <sync.h>
#include <util/time.h>
#include <util/translation.h>

#define private public
#include <private_broadcast.h>
#undef private

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

constexpr int64_t BASE_TIME = 1700000000;
constexpr int64_t TICK_SEC = 60;
constexpr size_t MAX_STEPS = 48;

struct VarIdx {
    int now{-1};
    int tracked{-1};
    int timeAdded{-1};
    int planned{-1};
    int resolved{-1};
    int nodeTx{-1};
    int nodePickedAt{-1};
    int nodeConfirmedAt{-1};
    int nodeDisc{-1};
    int nextNode{-1};
    int numToOpen{-1};
    int act{-1};
    int obs{-1};
};

struct InfoObs {
    bool in{false};
    int time{0};
    int rem{0};
    int peers{0};
    int conf{0};
    bool operator==(const InfoObs&) const = default;
};

struct ModelObs {
    int now{1};
    int next_node{1};
    int num_to_open{0};
    std::array<bool, PB_NUM_TXS> tracked{};
    std::array<int, PB_NUM_TXS> time_added{};
    std::array<int, PB_NUM_TXS> planned{};
    std::array<bool, PB_NUM_TXS> resolved{};
    std::array<int, PB_MAX_NODES> node_tx{};
    std::array<int, PB_MAX_NODES> node_picked{};
    std::array<int, PB_MAX_NODES> node_confirmed{};
    std::array<bool, PB_MAX_NODES> node_disc{};
    std::array<bool, PB_NUM_TXS> pending{};
    std::array<bool, PB_NUM_TXS> stale{};
    std::array<InfoObs, PB_NUM_TXS> info{};
    std::string act;
    int act_t{0};
    int act_nd{0};
    int act_ret{0};
};

VarIdx g_v;
bool g_initialized = false;

void init_once()
{
    if (g_initialized) return;
    g_initialized = true;
    tlac_common::init_model();
    g_v.now = tlac_common::var_index("now");
    g_v.tracked = tlac_common::var_index("tracked");
    g_v.timeAdded = tlac_common::var_index("timeAdded");
    g_v.planned = tlac_common::var_index("planned");
    g_v.resolved = tlac_common::var_index("resolved");
    g_v.nodeTx = tlac_common::var_index("nodeTx");
    g_v.nodePickedAt = tlac_common::var_index("nodePickedAt");
    g_v.nodeConfirmedAt = tlac_common::var_index("nodeConfirmedAt");
    g_v.nodeDisc = tlac_common::var_index("nodeDisc");
    g_v.nextNode = tlac_common::var_index("nextNode");
    g_v.numToOpen = tlac_common::var_index("numToOpen");
    g_v.act = tlac_common::var_index("act");
    g_v.obs = tlac_common::var_index("obs");
}

ModelObs read_model_obs()
{
    using namespace tlac_common;
    ModelObs m;
    m.now = as_i32(cur_var(g_v.now));
    m.next_node = as_i32(cur_var(g_v.nextNode));
    m.num_to_open = as_i32(cur_var(g_v.numToOpen));

    for (int64_t t : to_int_set(cur_var(g_v.tracked))) {
        if (t >= 1 && t <= PB_NUM_TXS) m.tracked[t - 1] = true;
    }

    tlac_v vta = cur_var(g_v.timeAdded);
    tlac_v vpl = cur_var(g_v.planned);
    tlac_v vrs = cur_var(g_v.resolved);
    for (int t = 0; t < PB_NUM_TXS; ++t) {
        m.time_added[t] = static_cast<int>(fcn_int_at(vta, t + 1));
        m.planned[t] = static_cast<int>(fcn_int_at(vpl, t + 1));
        m.resolved[t] = fcn_bool_at(vrs, t + 1);
    }

    tlac_v vnt = cur_var(g_v.nodeTx);
    tlac_v vnp = cur_var(g_v.nodePickedAt);
    tlac_v vnc = cur_var(g_v.nodeConfirmedAt);
    tlac_v vnd = cur_var(g_v.nodeDisc);
    for (int n = 0; n < PB_MAX_NODES; ++n) {
        m.node_tx[n] = static_cast<int>(fcn_int_at(vnt, n + 1));
        m.node_picked[n] = static_cast<int>(fcn_int_at(vnp, n + 1));
        m.node_confirmed[n] = static_cast<int>(fcn_int_at(vnc, n + 1));
        m.node_disc[n] = fcn_bool_at(vnd, n + 1);
    }

    tlac_v vo = cur_var(g_v.obs);
    for (int64_t t : to_int_set(rec_get(vo, "pending"))) {
        if (t >= 1 && t <= PB_NUM_TXS) m.pending[t - 1] = true;
    }
    for (int64_t t : to_int_set(rec_get(vo, "stale"))) {
        if (t >= 1 && t <= PB_NUM_TXS) m.stale[t - 1] = true;
    }
    tlac_v vinf = rec_get(vo, "info");
    for (int t = 0; t < PB_NUM_TXS; ++t) {
        tlac_v r = fcn_get_int(vinf, t + 1);
        m.info[t] = InfoObs{
            .in = rec_bool(r, "in"),
            .time = static_cast<int>(rec_int(r, "time")),
            .rem = static_cast<int>(rec_int(r, "rem")),
            .peers = static_cast<int>(rec_int(r, "peers")),
            .conf = static_cast<int>(rec_int(r, "conf")),
        };
    }

    tlac_v va = cur_var(g_v.act);
    m.act = rec_str(va, "k");
    m.act_t = static_cast<int>(rec_int(va, "t"));
    m.act_nd = static_cast<int>(rec_int(va, "nd"));
    m.act_ret = static_cast<int>(rec_int(va, "ret"));
    return m;
}

CTransactionRef make_tx(uint32_t id)
{
    CMutableTransaction mtx;
    mtx.vin.resize(1);
    mtx.vin[0].nSequence = id;
    return MakeTransactionRef(mtx);
}

CService make_service(uint16_t port)
{
    in_addr ia{};
    ia.s_addr = htonl((10u << 24) | 1u);
    return CService{ia, static_cast<uint16_t>(10000 + port)};
}

int to_tick(NodeClock::time_point tp)
{
    auto sec = std::chrono::duration_cast<std::chrono::seconds>(tp.time_since_epoch()).count();
    if (sec <= 0) return 0;
    return static_cast<int>((sec - BASE_TIME) / TICK_SEC);
}

int add_result_code(PrivateBroadcast::AddResult r)
{
    switch (r) {
    case PrivateBroadcast::AddResult::Added: return 0;
    case PrivateBroadcast::AddResult::AlreadyPresent: return 1;
    case PrivateBroadcast::AddResult::QueueFull: return 2;
    }
    return -1;
}

struct Session {
    std::vector<CTransactionRef> txs;
    std::unique_ptr<PrivateBroadcast> pb;
    std::unique_ptr<CConnman::PrivateBroadcast> conn_pb;
    int tick{1};
    int next_node{1};

    Session()
    {
        txs.reserve(PB_NUM_TXS);
        for (int i = 1; i <= PB_NUM_TXS; ++i) txs.push_back(make_tx(static_cast<uint32_t>(i)));
    }

    int find_tx_idx(const CTransactionRef& target) const
    {
        for (size_t i = 0; i < txs.size(); ++i) {
            if (txs[i]->GetWitnessHash() == target->GetWitnessHash()) return static_cast<int>(i + 1);
        }
        return 0;
    }

    void reset()
    {
        tick = 1;
        next_node = 1;
        SetMockTime(std::chrono::seconds{BASE_TIME + tick * TICK_SEC});
        pb = std::make_unique<PrivateBroadcast>(PB_MAX_TXS, PB_MAX_ATTEMPTS);
        conn_pb = std::make_unique<CConnman::PrivateBroadcast>();
    }

    bool check_state(const ModelObs& m, bool abort_on_fail) const
    {
        bool c_hp = pb->HavePendingTransactions();
        bool m_hp = std::ranges::any_of(m.pending, [](bool b) { return b; });
        int c_open = static_cast<int>(conn_pb->NumToOpen());
        if (c_hp != m_hp || c_open != m.num_to_open || tick != m.now || next_node != m.next_node) {
            if (abort_on_fail) {
                std::fprintf(stderr, "top mismatch: hp=%d/%d open=%d/%d tick=%d/%d next=%d/%d\n",
                             (int)m_hp, (int)c_hp, m.num_to_open, c_open, m.now, tick, m.next_node, next_node);
                std::abort();
            }
            return false;
        }

        std::array<bool, PB_NUM_TXS> c_stale{};
        for (const auto& s : pb->GetStale()) {
            int idx = find_tx_idx(s);
            if (idx > 0) c_stale[idx - 1] = true;
        }
        for (int t = 1; t <= PB_NUM_TXS; ++t) {
            if (c_stale[t - 1] != m.stale[t - 1]) {
                if (abort_on_fail) {
                    std::fprintf(stderr, "stale mismatch tx %d: model=%d core=%d\n",
                                 t, (int)m.stale[t - 1], (int)c_stale[t - 1]);
                    std::abort();
                }
                return false;
            }
        }

        std::array<InfoObs, PB_NUM_TXS> c_info{};
        for (const auto& inf : pb->GetBroadcastInfo()) {
            int idx = find_tx_idx(inf.tx);
            if (idx > 0) {
                int conf = 0;
                for (const auto& p : inf.peers) {
                    if (p.received.has_value()) ++conf;
                }
                c_info[idx - 1] = InfoObs{
                    .in = true,
                    .time = to_tick(inf.time_added),
                    .rem = static_cast<int>(inf.attempts_remaining),
                    .peers = static_cast<int>(inf.peers.size()),
                    .conf = conf,
                };
            }
        }

        std::array<bool, PB_NUM_TXS> c_tracked{};
        std::array<bool, PB_NUM_TXS> c_pending{};
        std::array<int, PB_NUM_TXS> c_time{};
        std::array<int, PB_NUM_TXS> c_planned{};
        std::array<bool, PB_NUM_TXS> c_resolved{};
        std::array<int, PB_MAX_NODES> c_nd_picked{};
        std::array<int, PB_MAX_NODES> c_nd_conf{};
        std::array<bool, PB_MAX_NODES> c_nd_disc{};
        {
            LOCK(pb->m_mutex);
            for (const auto& [tx_ref, st] : pb->m_transactions) {
                int idx = find_tx_idx(tx_ref);
                if (idx > 0) {
                    int k = idx - 1;
                    c_tracked[k] = true;
                    c_pending[k] = pb->IsPending(st);
                    c_time[k] = to_tick(st.time_added);
                    c_planned[k] = static_cast<int>(st.planned_sends);
                    c_resolved[k] = st.resolved;
                    for (const auto& ss : st.send_statuses) {
                        int nd = static_cast<int>(ss.nodeid);
                        if (nd >= 1 && nd <= PB_MAX_NODES) {
                            c_nd_picked[nd - 1] = to_tick(ss.picked);
                            c_nd_conf[nd - 1] = ss.confirmed.has_value() ? to_tick(*ss.confirmed) : 0;
                            c_nd_disc[nd - 1] = ss.disconnected;
                        }
                    }
                }
            }
        }

        for (int t = 1; t <= PB_NUM_TXS; ++t) {
            int k = t - 1;
            if (c_info[k] != m.info[k] || c_tracked[k] != m.tracked[k] || c_pending[k] != m.pending[k] ||
                c_time[k] != m.time_added[k] || c_planned[k] != m.planned[k] ||
                c_resolved[k] != m.resolved[k]) {
                if (abort_on_fail) {
                    std::fprintf(stderr, "tx %d mismatch: tr=%d/%d pend=%d/%d time=%d/%d pl=%d/%d res=%d/%d info=%d/%d\n",
                                 t, (int)m.tracked[k], (int)c_tracked[k], (int)m.pending[k], (int)c_pending[k],
                                 m.time_added[k], c_time[k], m.planned[k], c_planned[k],
                                 (int)m.resolved[k], (int)c_resolved[k], (int)m.info[k].in, (int)c_info[k].in);
                    std::abort();
                }
                return false;
            }
        }

        for (int nd = 1; nd <= PB_MAX_NODES; ++nd) {
            auto opt = pb->GetTxForNode(static_cast<NodeId>(nd));
            int c_tx = opt.has_value() ? find_tx_idx(*opt) : 0;
            int k = nd - 1;
            if (c_tx != m.node_tx[k] || c_nd_picked[k] != m.node_picked[k] ||
                c_nd_conf[k] != m.node_confirmed[k] || c_nd_disc[k] != m.node_disc[k]) {
                if (abort_on_fail) {
                    std::fprintf(stderr, "node %d mismatch: tx=%d/%d pk=%d/%d cf=%d/%d dc=%d/%d\n",
                                 nd, m.node_tx[k], c_tx, m.node_picked[k], c_nd_picked[k],
                                 m.node_confirmed[k], c_nd_conf[k], (int)m.node_disc[k], (int)c_nd_disc[k]);
                    std::abort();
                }
                return false;
            }
        }
        return true;
    }

    int apply(const ModelObs& cur)
    {
        const std::string& act = cur.act;
        const int t = cur.act_t;
        const int nd = cur.act_nd;
        if (act == "Tick") {
            ++tick;
            SetMockTime(std::chrono::seconds{BASE_TIME + tick * TICK_SEC});
            return 0;
        }
        if (act == "PickTx") {
            if (nd < 1 || nd > PB_MAX_NODES) return 2;
            auto opt = pb->PickTxForSend(static_cast<NodeId>(nd), make_service(static_cast<uint16_t>(nd)));
            int picked = opt.has_value() ? find_tx_idx(*opt) : 0;
            conn_pb->NumToOpenSub(1);
            next_node = nd + 1;
            return picked == cur.node_tx[nd - 1] ? 0 : 1;
        }
        if (act == "NodeConfirm") {
            if (nd < 1 || nd > PB_MAX_NODES) return 2;
            pb->NodeConfirmedReception(static_cast<NodeId>(nd));
            return 0;
        }
        if (act == "NodeDisconnect") {
            if (nd < 1 || nd > PB_MAX_NODES) return 2;
            pb->NodeDisconnected(static_cast<NodeId>(nd));
            return 0;
        }
        if (t < 1 || t > PB_NUM_TXS) return 2;
        const CTransactionRef& tx = txs[t - 1];
        if (act == "ReceiveFromNetwork" || act == "MarkResolved") {
            return (pb->MarkResolved(tx) ? 1 : 0) == cur.act_ret ? 0 : 1;
        }
        if (act == "TryGrantRetry") {
            bool granted = pb->TryGrantRetry(tx);
            if (granted) conn_pb->NumToOpenAdd(1);
            return (granted ? 1 : 0) == cur.act_ret ? 0 : 1;
        }
        if (act == "RemoveTx") {
            auto rem = pb->Remove(tx);
            if (rem.has_value()) conn_pb->NumToOpenSub(*rem);
            return rem.has_value() && static_cast<int>(*rem) == cur.act_ret ? 0 : 1;
        }
        if (act == "AddTx") {
            auto res = pb->Add(tx);
            if (res == PrivateBroadcast::AddResult::Added) {
                conn_pb->NumToOpenAdd(PrivateBroadcast::INITIAL_CONNECTION_COUNT);
            }
            return add_result_code(res) == cur.act_ret ? 0 : 1;
        }
        return 2;
    }
};

struct BfsCtx : tlac_common::BfsStats {
    Session sess;
};

int bfs_reset_cb(void* ud, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->sess.reset();
    return c->record_check(c->sess.check_state(read_model_obs(), false));
}

int bfs_step_cb(void* ud, const char* act, size_t, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    ModelObs cur = read_model_obs();
    if ("Do" + cur.act != act) {
        tlac_common::mismatch(false, "action record %s does not name action %s", cur.act.c_str(), act);
        return TLAC_BFS_CB_STOP;
    }
    int r = c->sess.apply(cur);
    if (r == 1) return c->on_mismatch();
    if (r != 0) {
        tlac_common::mismatch(false, "unknown/unmatched action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    return c->record_check(c->sess.check_state(cur, false));
}

int run_bfs_mode()
{
    BfsCtx ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();

    Session s;
    s.reset();
    s.check_state(read_model_obs(), true);

    size_t steps = size < MAX_STEPS ? size : MAX_STEPS;
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;
        if (tlac_fuzz_select_next(data[step] % n_succ) != TLAC_OK) std::abort();
        ModelObs cur = read_model_obs();
        if (s.apply(cur) != 0) {
            tlac_common::mismatch(true, "failed action: %s", cur.act.c_str());
        }
        s.check_state(cur, true);
    }
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
