#include "../../../tools/fuzz_tlac_common.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstring>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include <addrman.h>
#include <chainparams.h>
#include <netaddress.h>
#include <netbase.h>
#include <netgroup.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <streams.h>
#include <support/lockedpool.h>
#include <sync.h>
#include <util/sock.h>
#include <util/time.h>

#define private public
#define protected public
#include <net.h>
#undef private
#undef protected

#include <netmessagemaker.h>
#include <net_processing.h>
#include <validation.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>

#include "fuzz_tlac_np.h"

#ifndef TC_PEER_PROTO
#define TC_PEER_PROTO "v1"
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"transportconn_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;

constexpr ServiceFlags PEER_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr ServiceFlags LOCAL_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS | NODE_P2P_V2)};
constexpr int64_t BASE_TIME = 1700000000;
constexpr uint16_t PROXY_PORT = 9050;
constexpr size_t MAX_STEPS = 64;

bool g_last_dial_via_proxy{false};
std::vector<uint8_t> g_wire_tx;

CNetAddr MakeIPv4(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
    in_addr ia{};
    ia.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | (uint32_t(c) << 8) | uint32_t(d));
    return CNetAddr{ia};
}

CService MakeSvc(uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint16_t port)
{
    return CService{MakeIPv4(a, b, c, d), port};
}

class ProxyAwareSock final : public ZeroSock {
public:
    ProxyAwareSock() = default;
    ~ProxyAwareSock() override = default;

    int Connect(const sockaddr* addr, socklen_t addr_len) const override
    {
        CService dst;
        if (dst.SetSockAddr(addr, addr_len) && dst.IsLocal() && dst.GetPort() == PROXY_PORT) {
            m_socks = true;
            g_last_dial_via_proxy = true;
        } else {
            m_socks = false;
            g_last_dial_via_proxy = false;
        }
        return 0;
    }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        if (m_socks && m_socks_step < 2) {
            if (m_socks_step == 0) {
                m_reply = {0x05, 0x00};
            } else {
                m_reply = {0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0x20, 0x8d};
            }
            ++m_socks_step;
            return static_cast<ssize_t>(len);
        }
        const auto* p = static_cast<const uint8_t*>(data);
        g_wire_tx.insert(g_wire_tx.end(), p, p + len);
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int) const override
    {
        if (m_reply.empty()) return 0;
        const size_t n = std::min(len, m_reply.size());
        std::memcpy(buf, m_reply.data(), n);
        m_reply.erase(m_reply.begin(), m_reply.begin() + n);
        return static_cast<ssize_t>(n);
    }

private:
    mutable bool m_socks{false};
    mutable int m_socks_step{0};
    mutable std::vector<uint8_t> m_reply;
};

int CountPermits(std::counting_semaphore<>& sem)
{
    std::vector<CountingSemaphoreGrant<>> held;
    while (true) {
        CountingSemaphoreGrant<> g(sem, true);
        if (!g) break;
        held.push_back(std::move(g));
    }
    return static_cast<int>(held.size());
}

void DrainTransport(Transport& t, std::vector<uint8_t>& out)
{
    while (true) {
        const auto& [bytes, _more, _type] = t.GetBytesToSend(false);
        if (bytes.empty()) break;
        out.insert(out.end(), bytes.begin(), bytes.end());
        t.MarkBytesSent(bytes.size());
    }
}

bool FeedTransport(Transport& t, std::span<const uint8_t> sp)
{
    while (!sp.empty()) {
        size_t before = sp.size();
        if (!t.ReceivedBytes(sp)) return false;
        if (sp.size() == before) return false;
    }
    return true;
}

struct Observed {
    bool net_active{true};
    std::string conn_state;
    std::string proto;
    std::string conn_type;
    std::string proxy_mode;
    std::string t_stage;
    std::string reconn_type;
    std::string reconn_proxy;
    bool reconn_use_v2{false};
    bool grant_held{false};
    std::string hs_phase;
    bool hs_wtx{false};
    bool hs_a2{false};
};

struct VarIdx {
    int netActive{-1};
    int connState{-1};
    int proto{-1};
    int connType{-1};
    int proxyMode{-1};
    int tStage{-1};
    int reconnType{-1};
    int reconnProxy{-1};
    int reconnUseV2{-1};
    int grantHeld{-1};
    int hsPhase{-1};
    int hsWtx{-1};
    int hsA2{-1};
    int act{-1};
};

VarIdx g_v;
bool g_model_init{false};

void cleanup_harness();

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    (void)LockedPoolManager::Instance();
    std::atexit(cleanup_harness);
    tlac_common::init_model();
    g_v.netActive = tlac_common::var_index("netActive");
    g_v.connState = tlac_common::var_index("connState");
    g_v.proto = tlac_common::var_index("proto");
    g_v.connType = tlac_common::var_index("connType");
    g_v.proxyMode = tlac_common::var_index("proxyMode");
    g_v.tStage = tlac_common::var_index("tStage");
    g_v.reconnType = tlac_common::var_index("reconnType");
    g_v.reconnProxy = tlac_common::var_index("reconnProxy");
    g_v.reconnUseV2 = tlac_common::var_index("reconnUseV2");
    g_v.grantHeld = tlac_common::var_index("grantHeld");
    g_v.hsPhase = tlac_common::var_index("hsPhase");
    g_v.hsWtx = tlac_common::var_index("hsWtx");
    g_v.hsA2 = tlac_common::var_index("hsA2");
    g_v.act = tlac_common::var_index("act");
}

Observed read_model_obs()
{
    Observed m;
    m.net_active = tlac_common::as_bool(tlac_common::cur_var(g_v.netActive));
    m.conn_state = tlac_common::as_str(tlac_common::cur_var(g_v.connState));
    m.proto = tlac_common::as_str(tlac_common::cur_var(g_v.proto));
    m.conn_type = tlac_common::as_str(tlac_common::cur_var(g_v.connType));
    m.proxy_mode = tlac_common::as_str(tlac_common::cur_var(g_v.proxyMode));
    m.t_stage = tlac_common::as_str(tlac_common::cur_var(g_v.tStage));
    m.reconn_type = tlac_common::as_str(tlac_common::cur_var(g_v.reconnType));
    m.reconn_proxy = tlac_common::as_str(tlac_common::cur_var(g_v.reconnProxy));
    m.reconn_use_v2 = tlac_common::as_bool(tlac_common::cur_var(g_v.reconnUseV2));
    m.grant_held = tlac_common::as_bool(tlac_common::cur_var(g_v.grantHeld));
    m.hs_phase = tlac_common::as_str(tlac_common::cur_var(g_v.hsPhase));
    m.hs_wtx = tlac_common::as_bool(tlac_common::cur_var(g_v.hsWtx));
    m.hs_a2 = tlac_common::as_bool(tlac_common::cur_var(g_v.hsA2));
    return m;
}

struct ActTag {
    std::string op;
    std::string a1;
    std::string a2;
};

ActTag read_act_tag()
{
    ActTag tag;
    tlac_v av = tlac_common::cur_var(g_v.act);
    size_t n = tlac_v_len(av);
    if (n >= 1) tag.op = tlac_common::as_str(tlac_common::fcn_get_int(av, 1));
    if (n >= 2) tag.a1 = tlac_common::as_str(tlac_common::fcn_get_int(av, 2));
    if (n >= 3) tag.a2 = tlac_common::as_str(tlac_common::fcn_get_int(av, 3));
    return tag;
}

struct Harness {
    TestingSetup setup;
    CAddress out_addr;
    Proxy proxy_override;
    std::string peer_proto{TC_PEER_PROTO};

    std::unique_ptr<AddrMan> am;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::unique_ptr<V2Transport> peer_v2;
    std::vector<uint8_t> peer_hs_out;

    int base_out_permits{0};
    std::chrono::seconds now{BASE_TIME};
    uint64_t nonce_seq{1};

    Harness()
        : setup(ChainType::REGTEST, TestOpts{.extra_args = {"-nodebuglogfile"}}),
          out_addr(MakeSvc(1, 2, 3, 4, 8333), PEER_SERVICES),
          proxy_override(MakeSvc(127, 0, 0, 1, PROXY_PORT), false)
    {
        CreateSock = [](int, int, int) { return std::make_unique<ProxyAwareSock>(); };
    }

    ~Harness()
    {
        Destroy();
    }

    void Clock(std::chrono::seconds d)
    {
        now += d;
        SetMockTime(now);
    }

    void Destroy()
    {
        peer_v2.reset();
        peer_hs_out.clear();
        g_wire_tx.clear();
        if (connman && peerman) {
            {
                LOCK(connman->m_nodes_mutex);
                for (CNode* p : connman->m_nodes) {
                    p->fDisconnect = true;
                }
            }
            connman->DisconnectNodes();
            {
                LOCK(connman->m_reconnections_mutex);
                connman->m_reconnections.clear();
            }
            setup.m_node.validation_signals->SyncWithValidationInterfaceQueue();
            setup.m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        peerman.reset();
        connman.reset();
        am.reset();
    }

    void Reset()
    {
        Destroy();
        g_socks5_interrupt.reset();
        now = std::chrono::seconds{BASE_TIME};
        SetMockTime(now);
        g_last_dial_via_proxy = false;
        g_wire_tx.clear();
        peer_hs_out.clear();

        am = std::make_unique<AddrMan>(*setup.m_node.netgroupman, true, 0);
        CAddress init_a = out_addr;
        init_a.nTime = NodeSeconds{now - 3600s};
        am->Add({init_a}, MakeIPv4(3, 1, 0, 1));

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *am, *setup.m_node.netgroupman, Params());
        CConnman::Options opts;
        opts.m_local_services = LOCAL_SERVICES;
        opts.m_max_automatic_connections = 16;
        connman->Init(opts);
        connman->semOutbound = std::make_unique<std::counting_semaphore<>>(4);
        connman->SetPeerConnectTimeout(std::chrono::hours{10000});

        peerman = PeerManager::make(*connman, *am, nullptr, *setup.m_node.chainman, *setup.m_node.mempool, *setup.m_node.warnings, {});
        connman->SetMsgProc(peerman.get());
        setup.m_node.validation_signals->RegisterValidationInterface(peerman.get());

        base_out_permits = CountPermits(*connman->semOutbound);
        Clock(1s);
    }

    CNode* FindOutbound()
    {
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            if (!p->IsInboundConn()) return p;
        }
        return nullptr;
    }

    CSerializedNetMsg MakeVersion()
    {
        return NetMsg::Make(
            NetMsgType::VERSION,
            PROTOCOL_VERSION,
            Using<CustomUintFormatter<8>>(PEER_SERVICES),
            now.count(),
            int64_t{0},
            CNetAddr::V1(CService{}),
            int64_t{0},
            CNetAddr::V1(CService{}),
            uint64_t{0xfeedface0000ULL + (++nonce_seq)},
            std::string{},
            int32_t{0},
            true);
    }

    void FlushLocalSend(CNode& node)
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(node);
        }
        {
            LOCK(node.cs_vSend);
            connman->SocketSendData(node);
        }
        g_wire_tx.clear();
    }

    bool DeliverP2P(CNode& node, CSerializedNetMsg&& msg)
    {
        FlushLocalSend(node);
        std::vector<uint8_t> wire;
        if (dynamic_cast<const V2Transport*>(&*node.m_transport) != nullptr) {
            if (!peer_v2) return false;
            if (!peer_v2->SetMessageToSend(msg)) return false;
            DrainTransport(*peer_v2, wire);
        } else {
            V1Transport v1{node.GetId()};
            if (!v1.SetMessageToSend(msg)) return false;
            DrainTransport(v1, wire);
        }
        bool complete{false};
        if (!node.ReceiveMsgBytes(wire, complete)) return false;
        if (complete) {
            node.MarkReceivedMsgsForProcessing();
        }
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            node.fPauseSend = false;
            while (!node.fDisconnect && connman->ProcessMessagesOnce(node)) {}
        }
        FlushLocalSend(node);
        return true;
    }

    bool Step(const ActTag& tag)
    {
        if (tag.op == "OpenOutbound") {
            Clock(1s);
            g_wire_tx.clear();
            peer_hs_out.clear();
            peer_v2.reset();
            CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
            ConnectionType ct = (tag.a1 == "BLOCK") ? ConnectionType::BLOCK_RELAY : ConnectionType::OUTBOUND_FULL_RELAY;
            std::optional<Proxy> po = (tag.a2 == "PROXY") ? std::optional<Proxy>{proxy_override} : std::nullopt;
            if (!connman->OpenNetworkConnection(out_addr, true, std::move(grant), nullptr, ct, true, po)) return false;
            if (peer_proto == "v2") {
                peer_v2 = std::make_unique<V2Transport>(0, false);
            }
            return true;
        }
        if (tag.op == "SendV2Handshake") {
            CNode* p = FindOutbound();
            if (!p) return false;
            g_wire_tx.clear();
            {
                LOCK(p->cs_vSend);
                connman->SocketSendData(*p);
            }
            if (peer_v2) {
                if (!FeedTransport(*peer_v2, g_wire_tx)) return false;
                peer_hs_out.clear();
                DrainTransport(*peer_v2, peer_hs_out);
            }
            g_wire_tx.clear();
            return true;
        }
        if (tag.op == "RecvEarlyBytes") {
            CNode* p = FindOutbound();
            if (!p) return false;
            std::vector<uint8_t> chunk;
            if (peer_v2 && peer_hs_out.size() >= 16) {
                chunk.assign(peer_hs_out.begin(), peer_hs_out.begin() + 16);
                peer_hs_out.erase(peer_hs_out.begin(), peer_hs_out.begin() + 16);
            } else {
                chunk.assign(16, 0x42);
            }
            bool complete{false};
            return p->ReceiveMsgBytes(chunk, complete);
        }
        if (tag.op == "CompleteV2Handshake") {
            CNode* p = FindOutbound();
            if (!p || !peer_v2 || peer_hs_out.empty()) return false;
            bool complete{false};
            if (!p->ReceiveMsgBytes(peer_hs_out, complete)) return false;
            peer_hs_out.clear();
            g_wire_tx.clear();
            {
                LOCK(p->cs_vSend);
                connman->SocketSendData(*p);
            }
            if (!FeedTransport(*peer_v2, g_wire_tx)) return false;
            g_wire_tx.clear();
            return true;
        }
        if (tag.op == "PeerCloseOnV2" || tag.op == "PeerCloseOnV1") {
            CNode* p = FindOutbound();
            if (!p) return false;
            p->CloseSocketDisconnect();
            return true;
        }
        if (tag.op == "RecvVersion") {
            CNode* p = FindOutbound();
            if (!p) return false;
            Clock(1s);
            return DeliverP2P(*p, MakeVersion());
        }
        if (tag.op == "RecvWtxidRelay") {
            CNode* p = FindOutbound();
            if (!p) return false;
            return DeliverP2P(*p, NetMsg::Make(NetMsgType::WTXIDRELAY));
        }
        if (tag.op == "RecvSendAddrV2") {
            CNode* p = FindOutbound();
            if (!p) return false;
            return DeliverP2P(*p, NetMsg::Make(NetMsgType::SENDADDRV2));
        }
        if (tag.op == "RecvVerack") {
            CNode* p = FindOutbound();
            if (!p) return false;
            return DeliverP2P(*p, NetMsg::Make(NetMsgType::VERACK));
        }
        if (tag.op == "RecvPostVerackFeature") {
            CNode* p = FindOutbound();
            if (!p) return false;
            return DeliverP2P(*p, NetMsg::Make(NetMsgType::WTXIDRELAY));
        }
        if (tag.op == "ToggleNetworkActive") {
            connman->SetNetworkActive(!connman->GetNetworkActive());
            return true;
        }
        if (tag.op == "DisconnectNodes") {
            Clock(1s);
            connman->DisconnectNodes();
            peer_v2.reset();
            peer_hs_out.clear();
            return true;
        }
        if (tag.op == "PerformReconnections") {
            Clock(1s);
            g_wire_tx.clear();
            connman->PerformReconnections();
            return true;
        }
        return false;
    }

    static std::string KindStr(ConnectionType ct)
    {
        switch (ct) {
        case ConnectionType::OUTBOUND_FULL_RELAY: return "FULL";
        case ConnectionType::BLOCK_RELAY: return "BLOCK";
        default: return "NONE";
        }
    }

    Observed Observe()
    {
        Observed o;
        o.net_active = connman->GetNetworkActive();
        CNode* p = FindOutbound();
        if (!p) {
            o.conn_state = "NONE";
            o.proto = "NONE";
            o.conn_type = "NONE";
            o.proxy_mode = "NONE";
            o.t_stage = "NONE";
            o.hs_phase = "init";
            o.hs_wtx = false;
            o.hs_a2 = false;
        } else {
            o.conn_state = p->fDisconnect ? "MARKED" : "OPEN";
            o.conn_type = KindStr(p->m_conn_type);
            bool has_po = p->m_proxy_override.has_value();
            if (has_po != g_last_dial_via_proxy) {
                o.proxy_mode = "PROXY_MISMATCH";
            } else {
                o.proxy_mode = has_po ? "PROXY" : "DIRECT";
            }
            const auto* v2 = dynamic_cast<const V2Transport*>(&*p->m_transport);
            if (v2 != nullptr) {
                o.proto = "V2";
                const auto info = v2->GetInfo();
                if (info.transport_type == TransportProtocolType::V2) {
                    o.t_stage = v2->ShouldReconnectV1() ? "V2_BAD_RECONN" : "V2_READY";
                } else {
                    bool recv_empty = false;
                    {
                        LOCK(v2->m_recv_mutex);
                        recv_empty = v2->m_recv_buffer.empty();
                    }
                    bool sent_hdr = false;
                    {
                        LOCK(v2->m_send_mutex);
                        sent_hdr = v2->m_sent_v1_header_worth;
                    }
                    if (!recv_empty) {
                        o.t_stage = v2->ShouldReconnectV1() ? "V2_BAD_PARTIAL" : "V2_PARTIAL";
                    } else if (sent_hdr) {
                        o.t_stage = v2->ShouldReconnectV1() ? "V2_SENT" : "V2_BAD_SENT";
                    } else {
                        o.t_stage = v2->ShouldReconnectV1() ? "V2_BAD_WAIT" : "V2_WAIT";
                    }
                }
            } else {
                o.proto = "V1";
                o.t_stage = p->m_transport->ShouldReconnectV1() ? "V1_BAD_RECONN" : "V1_READY";
            }
            if (p->fDisconnect) {
                o.hs_phase = "disc";
            } else if (p->fSuccessfullyConnected) {
                o.hs_phase = "conn";
            } else if (p->nVersion != 0) {
                o.hs_phase = "ver";
            } else {
                o.hs_phase = "init";
            }
            o.hs_wtx = TcPeerWtxidRelay(*peerman, p->GetId());
            o.hs_a2 = TcPeerWantsAddrV2(*peerman, p->GetId());
        }

        {
            LOCK(connman->m_reconnections_mutex);
            if (connman->m_reconnections.empty()) {
                o.reconn_type = "NONE";
                o.reconn_proxy = "NONE";
                o.reconn_use_v2 = false;
            } else if (connman->m_reconnections.size() == 1) {
                const auto& item = connman->m_reconnections.front();
                o.reconn_type = KindStr(item.conn_type);
                o.reconn_proxy = item.proxy_override.has_value() ? "PROXY" : "DIRECT";
                o.reconn_use_v2 = item.use_v2transport;
            } else {
                o.reconn_type = "MULTI";
                o.reconn_proxy = "MULTI";
                o.reconn_use_v2 = false;
            }
        }

        int rem = CountPermits(*connman->semOutbound);
        o.grant_held = (rem == base_out_permits - 1);
        if (rem != base_out_permits && rem != base_out_permits - 1) {
            o.conn_state = "GRANT_LEAK";
        }
        return o;
    }

    bool CheckState(const Observed& m, bool abort_on_mismatch)
    {
        Observed c = Observe();
        if (c.net_active != m.net_active ||
            c.conn_state != m.conn_state ||
            c.proto != m.proto ||
            c.conn_type != m.conn_type ||
            c.proxy_mode != m.proxy_mode ||
            c.t_stage != m.t_stage ||
            c.reconn_type != m.reconn_type ||
            c.reconn_proxy != m.reconn_proxy ||
            c.reconn_use_v2 != m.reconn_use_v2 ||
            c.grant_held != m.grant_held ||
            c.hs_phase != m.hs_phase ||
            c.hs_wtx != m.hs_wtx ||
            c.hs_a2 != m.hs_a2) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "transportconn mismatch model=(net=%d st=%s pr=%s ct=%s px=%s ts=%s rt=%s rp=%s rv2=%d gr=%d hs=%s w=%d a2=%d) "
                "core=(net=%d st=%s pr=%s ct=%s px=%s ts=%s rt=%s rp=%s rv2=%d gr=%d hs=%s w=%d a2=%d)",
                (int)m.net_active, m.conn_state.c_str(), m.proto.c_str(), m.conn_type.c_str(),
                m.proxy_mode.c_str(), m.t_stage.c_str(), m.reconn_type.c_str(), m.reconn_proxy.c_str(),
                (int)m.reconn_use_v2, (int)m.grant_held, m.hs_phase.c_str(), (int)m.hs_wtx, (int)m.hs_a2,
                (int)c.net_active, c.conn_state.c_str(), c.proto.c_str(), c.conn_type.c_str(),
                c.proxy_mode.c_str(), c.t_stage.c_str(), c.reconn_type.c_str(), c.reconn_proxy.c_str(),
                (int)c.reconn_use_v2, (int)c.grant_held, c.hs_phase.c_str(), (int)c.hs_wtx, (int)c.hs_a2);
        }
        return true;
    }
};

std::unique_ptr<Harness> g_h;

void cleanup_harness()
{
    g_h.reset();
}

Harness& get_harness()
{
    if (!g_h) {
        tlac_common::init_pid_tmp("transportconn_tlac");
        g_h = std::make_unique<Harness>();
    }
    return *g_h;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            Harness& h = get_harness();
            h.Reset();
            return h.CheckState(read_model_obs(), false);
        },
        [](const char*, size_t) {
            Harness& h = get_harness();
            ActTag tag = read_act_tag();
            if (!h.Step(tag)) {
                return tlac_common::mismatch(false, "step failed: op=%s a1=%s a2=%s",
                                             tag.op.c_str(), tag.a1.c_str(), tag.a2.c_str());
            }
            return h.CheckState(read_model_obs(), false);
        },
        []() {
            g_h.reset();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    Harness& h = get_harness();
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) {
            h.Reset();
            h.CheckState(read_model_obs(), true);
        },
        [&](const char*, size_t) {
            ActTag tag = read_act_tag();
            if (!h.Step(tag)) std::abort();
            h.CheckState(read_model_obs(), true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_mode)
