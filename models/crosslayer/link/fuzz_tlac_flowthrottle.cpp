#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <chain.h>
#include <chainparams.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/fs.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <arpa/inet.h>
#include <atomic>
#include <cerrno>
#include <functional>
#include <limits>
#include <list>
#include <memory>
#include <tuple>

using namespace std::chrono_literals;

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"flowthrottle_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t SEND_BUF_MAX = 32ULL << 10;
constexpr size_t RECV_FLOOD_MAX = 32ULL << 10;
constexpr size_t RECV_MSG_SIZE = 20ULL << 10;
constexpr size_t MAX_STEPS = 12;

Mutex CNode::* RecvQueueMutexMember();
template <Mutex CNode::* P>
struct RecvQueueMutexAccess {
    friend Mutex CNode::* RecvQueueMutexMember() { return P; }
};
template struct RecvQueueMutexAccess<&CNode::m_msg_process_queue_mutex>;

std::list<CNetMessage> CNode::* RecvQueueMember();
template <std::list<CNetMessage> CNode::* P>
struct RecvQueueAccess {
    friend std::list<CNetMessage> CNode::* RecvQueueMember() { return P; }
};
template struct RecvQueueAccess<&CNode::m_msg_process_queue>;

CService MakeV1(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
    in_addr ip{};
    ip.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | (uint32_t(c) << 8) | uint32_t(d));
    return CService{CNetAddr{ip}, 8333};
}

struct MockFlowSock : ZeroSock {
    mutable std::atomic<size_t> send_budget{0};

    ssize_t Send(const void*, size_t len, int) const override
    {
        size_t rem = send_budget.load();
        if (rem == 0) {
            errno = EAGAIN;
            return -1;
        }
        size_t n = std::min(len, rem);
        if (rem != std::numeric_limits<size_t>::max()) {
            send_budget.store(rem - n);
        }
        return static_cast<ssize_t>(n);
    }

    bool WaitMany(std::chrono::milliseconds, EventsPerSock& events_per_sock) const override
    {
        for (auto& [sock, events] : events_per_sock) {
            const auto* ms = dynamic_cast<const MockFlowSock*>(sock.get());
            if (ms && ms->send_budget.load() > 0) {
                events.occurred = events.requested & Sock::SendEvent;
            } else {
                events.occurred = 0;
            }
        }
        return true;
    }
};

size_t CountQueued(CNode& node, const std::string& type)
{
    LOCK(node.cs_vSend);
    size_t cnt = 0;
    const auto& [to_send, _more, msg_type] = node.m_transport->GetBytesToSend(false);
    if (!to_send.empty() && msg_type == type) ++cnt;
    for (const auto& m : node.vSendMsg) {
        if (m.m_type == type) ++cnt;
    }
    return cnt;
}

struct Harness : TestChain100Setup {
    NetGroupManager ngm{NetGroupManager::NoAsmap()};
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* h_peer{nullptr};
    std::unique_ptr<CNode> f_norm;
    std::unique_ptr<CNode> f_dl;
    std::shared_ptr<MockFlowSock> h_sock;
    std::shared_ptr<MockFlowSock> fn_sock;
    std::shared_ptr<MockFlowSock> fd_sock;
    uint256 hist_hash;
    CScript p2pk;
    NodeId next_id{0};
    std::chrono::seconds t_base{1'700'000'000s};
    std::chrono::seconds t_active{1'700'000'120s};
    int hist_normal_served{0};
    int hist_download_served{0};

    Harness() : TestChain100Setup{ChainType::REGTEST}
    {
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        int64_t hist_time{0};
        {
            LOCK(cs_main);
            const CBlockIndex* pindex = m_node.chainman->ActiveChain()[1];
            hist_hash = pindex->GetBlockHash();
            hist_time = pindex->GetBlockTime();
        }
        p2pk = CScript{} << ToByteVector(coinbaseKey.GetPubKey()) << OP_CHECKSIG;
        SetMockTime(std::chrono::seconds{hist_time + 14 * 86400});
        CreateAndProcessBlock({}, p2pk);
        SetMockTime(t_base);
    }

    ~Harness()
    {
        Teardown();
        SetMockTime(0s);
    }

    void Teardown()
    {
        if (peerman) {
            if (f_norm) peerman->FinalizeNode(*f_norm);
            if (f_dl) peerman->FinalizeNode(*f_dl);
        }
        f_norm.reset();
        f_dl.reset();
        if (connman) {
            for (CNode* n : connman->TestNodes()) {
                peerman->FinalizeNode(*n);
            }
            connman->ClearTestNodes();
        }
        h_peer = nullptr;
        h_sock.reset();
        fn_sock.reset();
        fd_sock.reset();
        peerman.reset();
        connman.reset();
        addrman.reset();
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        V1Transport t{n.GetId()};
        if (!t.SetMessageToSend(m)) std::abort();
        bool complete{false};
        while (true) {
            const auto& [to_send, _more, _msg_type] = t.GetBytesToSend(false);
            if (to_send.empty()) break;
            connman->NodeReceiveMsgBytes(n, to_send, complete);
            t.MarkBytesSent(to_send.size());
        }
    }

    void DrainPeerSend(CNode& n, MockFlowSock& s, bool via_handler)
    {
        s.send_budget.store(std::numeric_limits<size_t>::max());
        if (via_handler) {
            connman->SocketHandlerPublic();
        } else {
            connman->FlushSendBuffer(n);
        }
        s.send_budget.store(0);
        connman->FlushSendBuffer(n);
    }

    void HandshakePeer(CNode& n, MockFlowSock& sock, bool via_handler)
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->Handshake(n, true, SERVICES, SERVICES, PROTOCOL_VERSION, true);
        }
        uint64_t ping_nonce{0};
        bool has_ping{false};
        {
            LOCK(n.cs_vSend);
            for (const auto& m : n.vSendMsg) {
                if (m.m_type == NetMsgType::PING && m.data.size() == 8) {
                    DataStream ds{m.data};
                    ds >> ping_nonce;
                    has_ping = true;
                    break;
                }
            }
        }
        DrainPeerSend(n, sock, via_handler);
        if (has_ping) {
            Deliver(n, NetMsg::Make(NetMsgType::PONG, ping_nonce));
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ProcessMessagesOnce(n);
        }
    }

    std::pair<CNode*, std::shared_ptr<MockFlowSock>> AddTrackedPeer(uint8_t oct, NetPermissionFlags perms = NetPermissionFlags::None)
    {
        CAddress paddr{MakeV1(100, 50, oct, 1), SERVICES};
        auto sock = std::make_shared<MockFlowSock>();
        CNode* n = new CNode{++next_id, sock, paddr, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0,
                             CNodeOptions{.permission_flags = perms, .recv_flood_size = RECV_FLOOD_MAX}};
        connman->AddTestNode(*n);
        HandshakePeer(*n, *sock, true);
        return {n, sock};
    }

    std::pair<std::unique_ptr<CNode>, std::shared_ptr<MockFlowSock>> MakeAuxPeer(uint8_t oct, NetPermissionFlags perms = NetPermissionFlags::None)
    {
        CAddress paddr{MakeV1(100, 50, oct, 1), SERVICES};
        auto sock = std::make_shared<MockFlowSock>();
        auto n = std::make_unique<CNode>(++next_id, sock, paddr, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0,
                                         CNodeOptions{.permission_flags = perms, .recv_flood_size = RECV_FLOOD_MAX});
        HandshakePeer(*n, *sock, false);
        return {std::move(n), sock};
    }

    void ApplyConnOpts(uint64_t upload_limit)
    {
        CConnman::Options conn_opts;
        conn_opts.m_msgproc = peerman.get();
        conn_opts.nSendBufferMaxSize = SEND_BUF_MAX;
        conn_opts.nReceiveFloodSize = RECV_FLOOD_MAX;
        conn_opts.nMaxOutboundLimit = upload_limit;
        connman->Init(conn_opts);
    }

    void Reset()
    {
        Teardown();
        SetMockTime(t_active);
        addrman = std::make_unique<AddrMan>(ngm, true, 0);
        connman = std::make_unique<ConnmanTestMsg>(0x6802, 0x6802, *addrman, ngm, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        ApplyConnOpts(0);
        std::tie(h_peer, h_sock) = AddTrackedPeer(1);
        std::tie(f_norm, fn_sock) = MakeAuxPeer(3);
        std::tie(f_dl, fd_sock) = MakeAuxPeer(4, NetPermissionFlags::Download);
        hist_normal_served = 0;
        hist_download_served = 0;
    }

    int StepOfTime(NodeClock::time_point tp) const
    {
        const auto diff = std::chrono::duration_cast<std::chrono::seconds>(tp - NodeClock::time_point{t_active}).count();
        if (diff == 0) return 0;
        if (diff == 600) return 1;
        if (diff == 1260) return 2;
        return -2;
    }

    int StallStartStep() const
    {
        if (!h_peer->fPauseSend.load()) return -1;
        const auto ts = h_peer->m_pause_send_since.load();
        if (ts == NodeClock::epoch) return -1;
        return StepOfTime(ts);
    }

    size_t SendMem(CNode& n) const
    {
        LOCK(n.cs_vSend);
        const auto& [to_send, _more, _msg_type] = n.m_transport->GetBytesToSend(false);
        if (to_send.empty() && n.vSendMsg.empty()) return 0;
        return n.m_send_memusage + n.m_transport->GetSendMemoryUsage();
    }

    int SendLevel(CNode& n) const
    {
        const size_t mem = SendMem(n);
        if (mem == 0) return 0;
        if (mem <= SEND_BUF_MAX) return 1;
        return 2;
    }

    size_t RecvQueueCount(CNode& n) const
    {
        LOCK(n.*RecvQueueMutexMember());
        return (n.*RecvQueueMember()).size();
    }

    void PushSmallSend()
    {
        connman->PushMessage(h_peer, NetMsg::Make(NetMsgType::PING, uint64_t{11}));
    }

    void PushLargeSend()
    {
        std::vector<unsigned char> big(48ULL << 10, 0x42);
        connman->PushMessage(h_peer, NetMsg::Make(NetMsgType::PONG, big));
    }

    void PartialFlushSend()
    {
        h_sock->send_budget.store(128);
        connman->SocketHandlerPublic();
        h_sock->send_budget.store(0);
    }

    void FlushSend()
    {
        h_sock->send_budget.store(std::numeric_limits<size_t>::max());
        connman->SocketHandlerPublic();
        h_sock->send_budget.store(0);
    }

    void TickAndCheckInactivity()
    {
        const int cur = StepOfTime(NodeClock::now());
        if (cur == 0) {
            SetMockTime(t_active + 10min);
        } else {
            SetMockTime(t_active + 21min);
        }
        connman->SocketHandlerPublic();
    }

    void DeliverNoop(CNode& n)
    {
        std::vector<unsigned char> payload(RECV_MSG_SIZE, 0x24);
        Deliver(n, NetMsg::Make("noop", payload));
        n.MarkReceivedMsgsForProcessing();
    }

    void RecvSmall()
    {
        DeliverNoop(*h_peer);
    }

    void RecvFlood()
    {
        const size_t cur = RecvQueueCount(*h_peer);
        if (cur == 0) DeliverNoop(*h_peer);
        if (cur < 2) DeliverNoop(*h_peer);
    }

    void PollRecv()
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ProcessMessagesOnce(*h_peer);
    }

    void EnableUploadTarget()
    {
        ApplyConnOpts(1024);
    }

    void ReqHistNormal()
    {
        std::vector<CInv> invs{CInv{MSG_BLOCK, hist_hash}};
        Deliver(*f_norm, NetMsg::Make(NetMsgType::GETDATA, invs));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ProcessMessagesOnce(*f_norm);
            peerman->SendMessages(*f_norm);
        }
        if (CountQueued(*f_norm, NetMsgType::BLOCK) > 0) {
            hist_normal_served = 1;
        }
        connman->FlushSendBuffer(*f_norm);
    }

    void ReqHistDownload()
    {
        std::vector<CInv> invs{CInv{MSG_BLOCK, hist_hash}};
        Deliver(*f_dl, NetMsg::Make(NetMsgType::GETDATA, invs));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ProcessMessagesOnce(*f_dl);
            peerman->SendMessages(*f_dl);
        }
        if (CountQueued(*f_dl, NetMsgType::BLOCK) > 0 && !f_dl->fDisconnect.load()) {
            hist_download_served = 1;
        }
        connman->FlushSendBuffer(*f_dl);
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "PushSmallSend") == 0) {
            PushSmallSend();
        } else if (std::strcmp(act, "PushLargeSend") == 0) {
            PushLargeSend();
        } else if (std::strcmp(act, "PartialFlushSend") == 0) {
            PartialFlushSend();
        } else if (std::strcmp(act, "FlushSend") == 0) {
            FlushSend();
        } else if (std::strcmp(act, "TickAndCheckInactivity") == 0) {
            TickAndCheckInactivity();
        } else if (std::strcmp(act, "RecvSmall") == 0) {
            RecvSmall();
        } else if (std::strcmp(act, "RecvFlood") == 0) {
            RecvFlood();
        } else if (std::strcmp(act, "PollRecv") == 0) {
            PollRecv();
        } else if (std::strcmp(act, "EnableUploadTarget") == 0) {
            EnableUploadTarget();
        } else if (std::strcmp(act, "ReqHistNormal") == 0) {
            ReqHistNormal();
        } else if (std::strcmp(act, "ReqHistDownload") == 0) {
            ReqHistDownload();
        } else {
            return false;
        }
        return true;
    }
};

struct VarIdx {
    int now{-1};
    int hSend{-1};
    int hPauseSend{-1};
    int hStallStart{-1};
    int hLastSend{-1};
    int hLastRecv{-1};
    int hDisc{-1};
    int hRecvQ{-1};
    int hPauseRecv{-1};
    int uploadHit{-1};
    int histNormalDisc{-1};
    int histNormalServed{-1};
    int histDownloadServed{-1};
};

VarIdx g_v;
Harness* g_core = nullptr;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

void ensure_core()
{
    if (g_core && tlac_common::global_tmp().owner_pid == ::getpid()) return;
    tlac_common::global_tmp().ensure("flowthrottle_tlac");
    if (!g_core) g_core = new Harness();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.now = tlac_common::var_index("now");
    g_v.hSend = tlac_common::var_index("hSend");
    g_v.hPauseSend = tlac_common::var_index("hPauseSend");
    g_v.hStallStart = tlac_common::var_index("hStallStart");
    g_v.hLastSend = tlac_common::var_index("hLastSend");
    g_v.hLastRecv = tlac_common::var_index("hLastRecv");
    g_v.hDisc = tlac_common::var_index("hDisc");
    g_v.hRecvQ = tlac_common::var_index("hRecvQ");
    g_v.hPauseRecv = tlac_common::var_index("hPauseRecv");
    g_v.uploadHit = tlac_common::var_index("uploadHit");
    g_v.histNormalDisc = tlac_common::var_index("histNormalDisc");
    g_v.histNormalServed = tlac_common::var_index("histNormalServed");
    g_v.histDownloadServed = tlac_common::var_index("histDownloadServed");
}

bool check_obs(const Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    int c_now = h.StepOfTime(NodeClock::now());
    int c_hs = h.SendLevel(*h.h_peer);
    int c_hps = h.h_peer->fPauseSend.load() ? 1 : 0;
    int c_hst = h.StallStartStep();
    int c_hls = h.StepOfTime(h.h_peer->m_last_send.load());
    int c_hlr = h.StepOfTime(h.h_peer->m_last_recv.load());
    int c_hd = h.h_peer->fDisconnect.load() ? 1 : 0;
    int c_hrq = static_cast<int>(h.RecvQueueCount(*h.h_peer));
    int c_hpr = h.h_peer->fPauseRecv.load() ? 1 : 0;
    int c_uh = h.connman->OutboundTargetReached(true) ? 1 : 0;
    int c_hnd = h.f_norm->fDisconnect.load() ? 1 : 0;
    int c_hns = h.hist_normal_served;
    int c_hds = h.hist_download_served;

    int64_t m_now = tlac_common::as_int(tlac_common::cur_var(g_v.now));
    int64_t m_hs = tlac_common::as_int(tlac_common::cur_var(g_v.hSend));
    int m_hps = tlac_common::as_bool(tlac_common::cur_var(g_v.hPauseSend)) ? 1 : 0;
    int64_t m_hst = tlac_common::as_int(tlac_common::cur_var(g_v.hStallStart));
    int64_t m_hls = tlac_common::as_int(tlac_common::cur_var(g_v.hLastSend));
    int64_t m_hlr = tlac_common::as_int(tlac_common::cur_var(g_v.hLastRecv));
    int m_hd = tlac_common::as_bool(tlac_common::cur_var(g_v.hDisc)) ? 1 : 0;
    int64_t m_hrq = tlac_common::as_int(tlac_common::cur_var(g_v.hRecvQ));
    int m_hpr = tlac_common::as_bool(tlac_common::cur_var(g_v.hPauseRecv)) ? 1 : 0;
    int m_uh = tlac_common::as_bool(tlac_common::cur_var(g_v.uploadHit)) ? 1 : 0;
    int m_hnd = tlac_common::as_bool(tlac_common::cur_var(g_v.histNormalDisc)) ? 1 : 0;
    int64_t m_hns = tlac_common::as_int(tlac_common::cur_var(g_v.histNormalServed));
    int64_t m_hds = tlac_common::as_int(tlac_common::cur_var(g_v.histDownloadServed));

    if (c_now != m_now || c_hs != m_hs || c_hps != m_hps || c_hst != m_hst ||
        c_hls != m_hls || c_hlr != m_hlr || c_hd != m_hd || c_hrq != m_hrq ||
        c_hpr != m_hpr || c_uh != m_uh || c_hnd != m_hnd || c_hns != m_hns || c_hds != m_hds) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "flowthrottle mismatch step %zu (%s): got=(%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d) exp=(%lld,%lld,%d,%lld,%lld,%lld,%d,%lld,%d,%d,%d,%lld,%lld)",
            step, act, c_now, c_hs, c_hps, c_hst, c_hls, c_hlr, c_hd, c_hrq, c_hpr, c_uh, c_hnd, c_hns, c_hds,
            (long long)m_now, (long long)m_hs, m_hps, (long long)m_hst, (long long)m_hls, (long long)m_hlr, m_hd,
            (long long)m_hrq, m_hpr, m_uh, m_hnd, (long long)m_hns, (long long)m_hds);
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            ensure_core();
            g_core->Reset();
            return check_obs(*g_core, 0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) return tlac_common::mismatch(false, "flowthrottle unknown action: %s", act);
            return check_obs(*g_core, step_idx, act, false);
        },
        cleanup_all);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_core();
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->Reset();
            check_obs(*g_core, 0, "Init", true);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) std::abort();
            check_obs(*g_core, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
