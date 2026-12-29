#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <chainparams.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <cerrno>
#include <deque>
#include <functional>
#include <memory>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"msgflow_fuzz_tlac"};
};

#ifndef MSGFLOW_N
#define MSGFLOW_N 2
#endif
#ifndef MSGFLOW_RB
#define MSGFLOW_RB 1
#endif
#ifndef MSGFLOW_SB
#define MSGFLOW_SB 1
#endif
#ifndef MSGFLOW_ROOM
#define MSGFLOW_ROOM 1
#endif
#ifndef MSGFLOW_BIG
#define MSGFLOW_BIG 2
#endif
#ifndef MSGFLOW_WB
#define MSGFLOW_WB 2
#endif
#ifndef MSGFLOW_TT
#define MSGFLOW_TT 0
#endif

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr int CFG_N = MSGFLOW_N;
constexpr size_t CFG_RB = MSGFLOW_RB;
constexpr size_t CFG_SB = MSGFLOW_SB;
constexpr size_t CFG_ROOM = MSGFLOW_ROOM;
constexpr size_t CFG_BIG = MSGFLOW_BIG;
constexpr size_t CFG_WB = MSGFLOW_WB;
constexpr size_t CFG_TT = MSGFLOW_TT;
constexpr size_t MAX_STEPS = 48;

struct OutMsg {
    char kind;
    size_t wire;
};

struct PeerIO {
    std::deque<std::vector<uint8_t>> in;
    std::deque<OutMsg> outq;
    std::deque<char> kb;
    size_t partial{0};
};

struct HarnessIO {
    bool setup{true};
    int mode{0};
    int target{-1};
    size_t recv_n{0};
    size_t room{CFG_ROOM};
    std::vector<PeerIO> io;
    std::map<std::string, int> by_addr;
};
HarnessIO H;

class LinkSock : public ZeroSock
{
public:
    explicit LinkSock(int i) : m_i{i} {}

    ssize_t Send(const void*, size_t len, int) const override
    {
        if (H.setup) return len;
        PeerIO& p = H.io[m_i];
        size_t free = H.room > p.kb.size() ? H.room - p.kb.size() : 0;
        size_t avail = 0;
        for (size_t k = 0; k < std::min(free, p.outq.size()); ++k) avail += p.outq[k].wire;
        avail -= std::min(avail, p.partial);
        size_t n = std::min(len, avail);
        if (n == 0) {
            errno = EAGAIN;
            return -1;
        }
        p.partial += n;
        while (!p.outq.empty() && p.partial >= p.outq.front().wire) {
            p.partial -= p.outq.front().wire;
            p.kb.push_back(p.outq.front().kind);
            p.outq.pop_front();
        }
        return n;
    }

    ssize_t Recv(void* buf, size_t len, int) const override
    {
        if (H.setup || H.mode != 1 || H.target != m_i || H.recv_n == 0) {
            errno = EAGAIN;
            return -1;
        }
        PeerIO& p = H.io[m_i];
        std::vector<uint8_t> b;
        for (size_t k = 0; k < H.recv_n; ++k) {
            b.insert(b.end(), p.in.front().begin(), p.in.front().end());
            p.in.pop_front();
        }
        H.recv_n = 0;
        assert(b.size() <= len);
        std::memcpy(buf, b.data(), b.size());
        return b.size();
    }

    bool Wait(std::chrono::milliseconds, Event requested, Event* occurred = nullptr) const override
    {
        Event o = Occurs(requested);
        if (occurred) *occurred = o;
        return o != 0;
    }

    bool WaitMany(std::chrono::milliseconds, EventsPerSock& events_per_sock) const override
    {
        for (auto& [sock, ev] : events_per_sock) {
            auto* ls = dynamic_cast<const LinkSock*>(sock.get());
            ev.occurred = ls ? ls->Occurs(ev.requested) : 0;
        }
        return true;
    }

    Event Occurs(Event requested) const
    {
        if (H.target != m_i) return 0;
        if (H.mode == 1) return requested & RecvEvent;
        if (H.mode == 2) return requested & SendEvent;
        return 0;
    }

private:
    const int m_i;
};

std::vector<uint8_t> Wire(CSerializedNetMsg msg)
{
    V1Transport t{0};
    std::vector<uint8_t> out;
    bool ok = t.SetMessageToSend(msg);
    assert(ok);
    while (true) {
        const auto& [b, more, type] = t.GetBytesToSend(false);
        if (b.empty()) break;
        out.insert(out.end(), b.begin(), b.end());
        t.MarkBytesSent(b.size());
    }
    return out;
}

size_t RecvMem(const std::vector<uint8_t>& wire)
{
    V1Transport t{0};
    std::span<const uint8_t> s{wire};
    while (!s.empty()) {
        bool ok = t.ReceivedBytes(s);
        assert(ok);
    }
    assert(t.ReceivedMessageComplete());
    bool reject{false};
    CNetMessage m = t.GetReceivedMessage(NodeClock::time_point{}, reject);
    return m.GetMemoryUsage();
}

struct ModelSnap {
    std::array<bool, CFG_N> disc{};
    std::array<bool, CFG_N> pr{};
    std::array<bool, CFG_N> ps{};
    std::array<std::string, CFG_N> sq{};
    std::array<std::string, CFG_N> kb{};
    std::array<std::vector<std::string>, CFG_N> wire{};
    std::array<int, CFG_N> sp{};
    std::array<bool, CFG_N> sr{};
    std::set<int> todo;
};

struct VarIdx {
    int wire = -1;
    int pr = -1;
    int sq = -1;
    int kb = -1;
    int ps = -1;
    int disc = -1;
    int todo = -1;
    int sp = -1;
    int sr = -1;
};

std::unique_ptr<TestChain100Setup> g_setup;
std::unique_ptr<ConnmanTestMsg> g_connman;
std::unique_ptr<PeerManager> g_peerman;
NodeId g_next_id = 0;
int64_t g_tick_s = 0;
size_t g_l1 = 0, g_lb = 0, g_unit = 0, g_sunit = 0;
uint256 g_blk;
NodeSeconds g_t0{}, g_now{};
VarIdx g_v;
bool g_model_initialized = false;
bool g_core_initialized = false;

void cleanup_worker_tmp()
{
    H.setup = true;
    if (g_connman && g_peerman) {
        for (CNode* x : g_connman->TestNodes()) g_peerman->FinalizeNode(*x);
        g_connman->ClearTestNodes();
    }
    g_peerman.reset();
    g_connman.reset();
    g_setup.reset();
    tlac_common::cleanup_pid_tmp();
}

void ensure_worker_tmp()
{
    static bool registered = false;
    (void)tlac_common::init_pid_tmp("msgflow_tlac");
    if (!registered) {
        registered = true;
        std::atexit(cleanup_worker_tmp);
    }
}

CAddress rand_addr()
{
    CAddress a;
    do {
        a = CAddress{CService{CNetAddr{in_addr{g_setup->m_rng.rand32()}}, 8333}, SERVICES};
    } while (!a.IsRoutable());
    return a;
}

CSerializedNetMsg make_msg(const std::string& k)
{
    CSerializedNetMsg m;
    size_t len = g_l1;
    if (k == "L") {
        m.m_type = "zzbig";
        len = g_lb;
    } else if (k == "p") {
        m = NetMsg::Make(NetMsgType::PING, uint64_t{g_setup->m_rng.rand64()});
    } else {
        std::vector<CInv> v;
        for (char c : k.substr(1)) {
            if (c == 'b') v.emplace_back(MSG_WITNESS_BLOCK, g_blk);
            else v.emplace_back(MSG_WTX, g_setup->m_rng.rand256());
        }
        m = NetMsg::Make(NetMsgType::GETDATA, v);
    }
    assert(m.data.size() <= len);
    m.data.resize(len, 0x42);
    return m;
}

void init_connman(size_t sendmax)
{
    CConnman::Options o;
    o.m_msgproc = g_peerman.get();
    o.nSendBufferMaxSize = sendmax;
    o.nReceiveFloodSize = CFG_RB * g_unit;
    o.m_peer_connect_timeout = CFG_TT > 0 ? 1 : (1 << 30);
    o.m_max_automatic_connections = 125;
    o.m_capture_messages = true;
    g_connman->Init(o);
}

CNode* new_node(int i)
{
    auto sock = std::make_shared<LinkSock>(i);
    CAddress a = rand_addr();
    CNodeOptions opt;
    opt.recv_flood_size = CFG_RB * g_unit;
    CNode* x = new CNode{++g_next_id, sock, a, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0, std::move(opt)};
    g_connman->AddTestNode(*x);
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        g_connman->Handshake(*x, true, SERVICES, SERVICES, PROTOCOL_VERSION, true);
        for (int k = 0; k < 3; ++k) {
            g_peerman->SendMessages(*x);
            g_connman->FlushSendBuffer(*x);
        }
    }
    x->fPauseSend = false;
    H.by_addr[a.ToStringAddrPort()] = i;
    return x;
}

void init_model_once()
{
    if (g_model_initialized) return;
    g_model_initialized = true;
    tlac_common::init_model();
    g_v.wire = tlac_common::var_index("wire");
    g_v.pr = tlac_common::var_index("pr");
    g_v.sq = tlac_common::var_index("sq");
    g_v.kb = tlac_common::var_index("kb");
    g_v.ps = tlac_common::var_index("ps");
    g_v.disc = tlac_common::var_index("disc");
    g_v.todo = tlac_common::var_index("todo");
    g_v.sp = tlac_common::var_index("sp");
    g_v.sr = tlac_common::var_index("sr");
}

void ensure_core_once()
{
    if (g_core_initialized) return;
    g_core_initialized = true;
    ensure_worker_tmp();

    g_setup = std::make_unique<TestChain100Setup>();
    g_t0 = NodeSeconds{std::chrono::seconds{GetTime()}};
    g_now = g_t0;
    g_tick_s = CFG_TT > 0 ? static_cast<int64_t>(1200 / CFG_TT) : 0;
    SetMockTime(g_now);
    if (g_setup->m_node.chainman->IsInitialBlockDownload()) {
        static_cast<TestChainstateManager&>(*g_setup->m_node.chainman).JumpOutOfIbd();
    }
    CScript spk = CScript() << OP_RETURN;
    while (spk.size() < 4000 * CFG_WB) spk << std::vector<unsigned char>(500, 0x55);
    g_blk = g_setup->CreateAndProcessBlock({}, spk).GetHash();

    g_connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *g_setup->m_node.addrman, *g_setup->m_node.netgroupman, Params());
    PeerManager::Options opts;
    g_peerman = PeerManager::make(*g_connman, *g_setup->m_node.addrman, nullptr, *g_setup->m_node.chainman, *g_setup->m_node.mempool, *g_setup->m_node.warnings, opts);
    g_connman->SetMsgProc(g_peerman.get());
    g_connman->SetCaptureMessages(true);
    CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
        if (in || H.setup) return;
        auto it = H.by_addr.find(addr.ToStringAddrPort());
        if (it == H.by_addr.end()) return;
        char k = type == NetMsgType::BLOCK ? 'B' : type == NetMsgType::NOTFOUND ? 'N' : type == NetMsgType::PONG ? 'P' : type == NetMsgType::PING ? 'S' : '?';
        H.io[it->second].outq.push_back({k, data.size() + 24});
    };

    for (size_t a = 120; a < 4000 && !g_unit; ++a) {
        CSerializedNetMsg m1 = NetMsg::Make(NetMsgType::PING, uint64_t{1});
        m1.data.resize(a, 0);
        size_t u = RecvMem(Wire(std::move(m1)));
        for (size_t b = a * CFG_BIG - 300; b < a * CFG_BIG + 300; ++b) {
            CSerializedNetMsg mb;
            mb.m_type = "zzbig";
            mb.data.resize(b, 0);
            if (RecvMem(Wire(std::move(mb))) == CFG_BIG * u) {
                g_l1 = a;
                g_lb = b;
                g_unit = u;
                break;
            }
        }
    }
    assert(g_unit);

    init_connman(1 << 30);
    {
        CNode* x = new_node(0);
        H.setup = false;
        H.room = 0;
        H.io.assign(1, {});
        (void)g_connman->ReceiveMsgFrom(*x, make_msg("gb"));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            g_connman->ProcessMessagesOnce(*x);
        }
        {
            LOCK(x->cs_vSend);
            const size_t bmem = x->m_send_memusage + x->m_transport->GetSendMemoryUsage();
            g_sunit = bmem / CFG_WB;
            assert(CFG_WB == 1 || bmem == CFG_WB * g_sunit);
        }
        H.setup = true;
        for (CNode* n : g_connman->TestNodes()) g_peerman->FinalizeNode(*n);
        g_connman->ClearTestNodes();
        H.by_addr.clear();
    }
    init_connman(CFG_SB * g_sunit);
}

std::string decode_char_seq(tlac_v seq)
{
    std::string out;
    for (const auto& s : tlac_common::to_str_vec(seq)) out += s;
    return out;
}

ModelSnap read_model_snap()
{
    using namespace tlac_common;
    std::array<tlac_v, 40> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    ModelSnap s;
    for (int i = 0; i < CFG_N; ++i) {
        int64_t k = i + 1;
        s.disc[i] = fcn_bool_at(vs[g_v.disc], k);
        s.pr[i] = fcn_bool_at(vs[g_v.pr], k);
        s.ps[i] = fcn_bool_at(vs[g_v.ps], k);
        s.sq[i] = decode_char_seq(fcn_get_int(vs[g_v.sq], k));
        s.kb[i] = decode_char_seq(fcn_get_int(vs[g_v.kb], k));
        s.wire[i] = to_str_vec(fcn_get_int(vs[g_v.wire], k));
        s.sp[i] = static_cast<int>(fcn_int_at(vs[g_v.sp], k));
        s.sr[i] = fcn_bool_at(vs[g_v.sr], k);
    }
    for (int64_t x : to_int_set(vs[g_v.todo])) s.todo.insert(static_cast<int>(x));
    return s;
}

struct Session {
    std::vector<CNode*> nodes;
    std::array<bool, CFG_N> reset{};
    std::array<NodeClock::time_point, CFG_N> pause_since{};
    ModelSnap prev;

    void End()
    {
        H.setup = true;
        if (g_connman && g_peerman) {
            for (CNode* x : g_connman->TestNodes()) g_peerman->FinalizeNode(*x);
            g_connman->ClearTestNodes();
        }
        nodes.clear();
        H.by_addr.clear();
    }

    ~Session()
    {
        End();
    }

    void Begin()
    {
        ensure_core_once();
        End();
        g_now = g_t0;
        SetMockTime(g_now);
        H.setup = true;
        H.io.assign(CFG_N, {});
        H.by_addr.clear();
        nodes.clear();
        for (int i = 0; i < CFG_N; ++i) nodes.push_back(new_node(i));
        H.setup = false;
        H.room = CFG_ROOM;
        H.mode = 0;
        H.target = -1;
        reset.fill(false);
        pause_since.fill(NodeClock::time_point{});
        prev = read_model_snap();
    }

    void Sock(int i, int mode, size_t j)
    {
        H.mode = mode;
        H.target = i;
        H.recv_n = j;
        g_connman->SocketHandlerPublic();
        H.mode = 0;
        H.target = -1;
    }

    void Turn(int i)
    {
        CNode* x = nodes[i];
        if (x->fDisconnect) return;
        LOCK(NetEventsInterface::g_msgproc_mutex);
        g_connman->ProcessMessagesOnce(*x);
        if (CFG_TT == 0) g_peerman->SendMessages(*x);
    }

    void ReconnectNode(int i)
    {
        assert(CFG_N == 1);
        H.setup = true;
        g_peerman->FinalizeNode(*nodes[i]);
        g_connman->ClearTestNodes();
        H.by_addr.clear();
        H.io[i] = {};
        nodes[i] = new_node(i);
        H.setup = false;
    }

    bool CheckState(const ModelSnap& cur, size_t step, const char* act, bool abort_on_mismatch)
    {
        for (int i = 0; i < CFG_N; ++i) {
            CNode* x = nodes[i];
            bool c_disc = x->fDisconnect.load();
            bool c_pr = false;
            bool c_ps = false;
            std::string c_sq, c_kb;
            bool c_reset = false;
            if (!c_disc) {
                PeerIO& p = H.io[i];
                for (auto& m : p.outq) c_sq += m.kind;
                for (char c : p.kb) c_kb += c;
                size_t pending = 0;
                bool busy = false;
                {
                    LOCK(x->cs_vSend);
                    pending = x->vSendMsg.size();
                    const auto& [b, more, type] = x->m_transport->GetBytesToSend(false);
                    busy = !b.empty();
                }
                if (pending + (busy ? 1 : 0) != p.outq.size()) {
                    return tlac_common::mismatch(abort_on_mismatch, "step %zu (%s) peer %d: outq mismatch pending=%zu busy=%d outq=%zu",
                                                 step, act, i + 1, pending, (int)busy, p.outq.size());
                }
                c_pr = x->fPauseRecv.load();
                c_ps = x->fPauseSend.load();
                c_reset = reset[i] && c_ps;
                if (c_ps && x->m_pause_send_since.load() != pause_since[i]) {
                    return tlac_common::mismatch(
                        abort_on_mismatch,
                        "step %zu (%s) peer %d: pause_send_since mismatch",
                        step, act, i + 1);
                }
            }
            bool m_reset = cur.sr[i];
            if (c_disc != cur.disc[i] || c_pr != cur.pr[i] || c_ps != cur.ps[i] ||
                c_sq != cur.sq[i] || c_kb != cur.kb[i] || c_reset != m_reset) {
                return tlac_common::mismatch(
                    abort_on_mismatch,
                    "step %zu (%s) peer %d: mismatch model=(%d%d%d:%s:%s:%d) core=(%d%d%d:%s:%s:%d)",
                    step, act, i + 1,
                    (int)cur.disc[i], (int)cur.pr[i], (int)cur.ps[i], cur.sq[i].c_str(), cur.kb[i].c_str(), (int)m_reset,
                    (int)c_disc, (int)c_pr, (int)c_ps, c_sq.c_str(), c_kb.c_str(), (int)c_reset);
            }
        }
        return true;
    }

    bool Step(const char* act, size_t step_idx, bool abort_on_mismatch)
    {
        ModelSnap cur = read_model_snap();

        if (CFG_TT == 0) {
            g_now += std::chrono::seconds{1};
            SetMockTime(g_now);
        }
        const NodeClock::time_point mark{NodeClock::epoch + std::chrono::seconds{1}};
        std::array<NodeClock::time_point, CFG_N> before{};
        std::array<bool, CFG_N> was_paused{};
        for (int j = 0; j < CFG_N; ++j) {
            before[j] = nodes[j]->m_pause_send_since.load();
            was_paused[j] = nodes[j]->fPauseSend.load();
            if (CFG_TT > 0 && !was_paused[j]) nodes[j]->m_pause_send_since = mark;
        }

        bool mapped = false;
        if (std::strcmp(act, "NewRound") == 0) {
            mapped = true;
        } else if (std::strcmp(act, "Tick") == 0) {
            g_now += std::chrono::seconds{g_tick_s};
            SetMockTime(g_now);
            mapped = true;
        } else if (std::strcmp(act, "MHTurn") == 0) {
            for (int p : prev.todo) {
                if (!cur.todo.contains(p)) {
                    Turn(p - 1);
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "Timeout") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (!prev.disc[i] && cur.disc[i]) {
                    Sock(i, 0, 0);
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "Reconnect") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (prev.disc[i] && !cur.disc[i]) {
                    ReconnectNode(i);
                    was_paused[i] = true;
                    before[i] = nodes[i]->m_pause_send_since.load();
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "SockSend") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (prev.sq[i] != cur.sq[i]) {
                    Sock(i, 2, 0);
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "SockRecv") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (prev.wire[i].size() > cur.wire[i].size()) {
                    Sock(i, 1, prev.wire[i].size() - cur.wire[i].size());
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "PeerRead") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (prev.kb[i] != cur.kb[i]) {
                    if (!H.io[i].kb.empty()) H.io[i].kb.pop_front();
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "SMPush") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (prev.sp[i] != cur.sp[i]) {
                    LOCK(NetEventsInterface::g_msgproc_mutex);
                    g_peerman->SendPings();
                    g_peerman->SendMessages(*nodes[i]);
                    mapped = true;
                    break;
                }
            }
        } else if (std::strcmp(act, "HonestSend") == 0 || std::strcmp(act, "AdvSend") == 0) {
            for (int i = 0; i < CFG_N; ++i) {
                if (cur.wire[i].size() > prev.wire[i].size()) {
                    H.io[i].in.push_back(Wire(make_msg(cur.wire[i].back())));
                    mapped = true;
                    break;
                }
            }
        }

        if (!mapped) {
            return tlac_common::mismatch(abort_on_mismatch, "step %zu: unmapped action %s", step_idx, act);
        }

        for (int j = 0; j < CFG_N; ++j) {
            if (CFG_TT > 0 && !was_paused[j]) {
                reset[j] = nodes[j]->m_pause_send_since.load() != mark;
                if (!reset[j]) nodes[j]->m_pause_send_since = before[j];
            } else {
                reset[j] = nodes[j]->m_pause_send_since.load() != before[j];
            }
            if (cur.sr[j]) pause_since[j] = g_now;
            else if (!cur.ps[j]) pause_since[j] = NodeClock::time_point{};
        }

        bool ok = CheckState(cur, step_idx, act, abort_on_mismatch);
        prev = std::move(cur);
        return ok;
    }
};

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            sess.Begin();
            return sess.CheckState(sess.prev, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            return sess.Step(act, step_idx, false);
        },
        [&]() {
            sess.End();
            cleanup_worker_tmp();
        });
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    Session sess;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            sess.Begin();
            sess.CheckState(sess.prev, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!sess.Step(act, step_idx, true)) std::abort();
            return true;
        });
    sess.End();
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_one)
