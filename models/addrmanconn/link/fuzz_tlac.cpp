#include "../../../tools/fuzz_tlac_common.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <cerrno>
#include <functional>
#include <memory>
#include <optional>

#include <banman.h>
#include <chainparams.h>
#include <common/bloom.h>
#include <net_permissions.h>
#include <netaddress.h>
#include <netbase.h>
#include <netgroup.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <streams.h>
#include <sync.h>
#include <util/fs.h>
#include <util/sock.h>
#include <util/time.h>

#define private public
#define protected public
#include <addrman.h>
#include <addrman_impl.h>
#include <net.h>
#undef private
#undef protected

#include <netmessagemaker.h>
#include <net_processing.h>
#include <validation.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>

#ifndef ADDRMANCONN_ENABLE_RELAY
#define ADDRMANCONN_ENABLE_RELAY 0
#endif
#ifndef ADDRMANCONN_FETCH_BY_NAME
#define ADDRMANCONN_FETCH_BY_NAME 0
#endif
#ifndef ADDRMANCONN_NAME_LOOKUP
#define ADDRMANCONN_NAME_LOOKUP 1
#endif
#ifndef ADDRMANCONN_NAME_PROXY
#define ADDRMANCONN_NAME_PROXY 0
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"addrmanconn_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;

constexpr ServiceFlags FULL_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr ServiceFlags LOCAL_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr int64_t BASE_TIME = 1700000000;
constexpr int64_t BAN_DURATION = 100 * 86400;
constexpr size_t MAX_STEPS = 200;

struct SentWire {
    CAddress peer_addr;
    std::string type;
    std::vector<unsigned char> data;
};

bool g_fail_connect{false};
std::vector<SentWire> g_sent;

class FailConnectSock : public ZeroSock {
public:
    int Connect(const sockaddr*, socklen_t) const override
    {
        errno = ECONNREFUSED;
        return -1;
    }
};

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

struct FileGuard {
    fs::path p1;
    fs::path p2;
    ~FileGuard()
    {
        std::error_code ec;
        if (!p1.empty()) fs::remove(p1, ec);
        if (!p2.empty()) fs::remove(p2, ec);
    }
};

struct Observed {
    bool banned_a1{false};
    bool disc_a1{false};
    bool net_active{false};
    std::string cache_state;
    std::string in1_relay;
    std::string in2_relay;
    std::string in3_relay;
    bool in1_rate_ltd{false};
    std::string in3_rate_state;
    bool in1_sent_a3{false};
    bool a3_in_addrman{false};
    std::string in2_a3_state;
    std::string in3_a1_relay;
    std::string tried_owner;
    std::string a2_svc;
    std::string a1_try_state;
    bool a1_good_fresh{false};
    std::string coll_age;
    std::string in_a1_conn;
    bool already_conn_a1{false};
    std::string blk_state;
    bool blk_addr_relay{false};
    bool cur_anchors_has_a1{false};
    bool saved_anchor_a1{false};
    bool fetch_queued{false};
    std::string fetch_state;
    std::string add_node_mode;
    bool add_node_contained{false};
    std::string last_wired_by;
};

struct Harness {
    TestingSetup setup;
    fs::path ban_file;
    fs::path ban_json;
    FileGuard guard;
    bool enable_relay{ADDRMANCONN_ENABLE_RELAY != 0};
    std::string fetch_dest;

    CAddress addr1;
    CAddress addr2;
    CAddress addr_probe;
    CAddress addr_relay;
    std::vector<CAddress> fillers;
    CService bind_clearnet;
    CService in1_svc;
    CService in2_svc;
    CService in3_svc;
    CService unauth_in_a1_svc;
    CAddress addnode_canon_addr;
    std::string addnode_canon_str{"2001:470::1"};
    std::string addnode_noncanon_str{"2001:0470::1"};

    std::unique_ptr<BanMan> bm;
    std::unique_ptr<AddrMan> am;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;

    NodeId in1_id{-1};
    NodeId in2_id{-1};
    NodeId in3_id{-1};
    uint64_t relay_net_key{0};
    std::chrono::seconds now{BASE_TIME};
    uint64_t nonce_seq{1};

    std::string in1_relay{"IDLE"};
    std::string in2_relay{"IDLE"};
    std::string in3_relay{"IDLE"};
    bool in1_sent_a3{false};
    std::string in2_a3_state{"NONE"};
    std::string in3_a1_relay{"IDLE"};
    std::string last_wired_by{"NONE"};

    Harness()
        : setup(ChainType::REGTEST, TestOpts{.extra_args = {"-nodebuglogfile"}})
    {
        const char* tmp_env = std::getenv("TMPDIR");
        fs::path tmp_dir = fs::PathFromString((tmp_env && *tmp_env) ? tmp_env : "/tmp");
        std::error_code ec;
        fs::create_directories(tmp_dir, ec);
        ban_file = tmp_dir / fs::PathFromString("addrmanconn_fuzz_ban_" + std::to_string(getpid()));
        ban_json = fs::PathFromString(ban_file.utf8string() + ".json");
        guard = FileGuard{ban_file, ban_json};

        g_reachable_nets.Add(NET_IPV4);
        g_reachable_nets.Add(NET_IPV6);
        fListen = false;

        CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
            if (g_fail_connect) return std::make_unique<FailConnectSock>();
            return std::make_unique<ZeroSock>();
        };
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };

        bind_clearnet = MakeSvc(127, 0, 0, 1, 8333);
        in1_svc = MakeSvc(1, 10, 0, 1, 40001);
        in2_svc = MakeSvc(1, 11, 0, 1, 40002);
        in3_svc = MakeSvc(1, 12, 0, 1, 40003);
        addr_probe = CAddress{MakeSvc(1, 50, 0, 1, 8333), FULL_SERVICES};

        fNameLookup = ADDRMANCONN_NAME_LOOKUP != 0;
        if (ADDRMANCONN_NAME_PROXY) SetNameProxy(Proxy{MakeSvc(127, 0, 0, 1, 9050), true});
        g_dns_lookup = [this](const std::string& name, bool allow_lookup) -> std::vector<CNetAddr> {
            auto numeric = WrappedGetAddrInfo(name, false);
            if (!numeric.empty()) return numeric;
            if (allow_lookup && name == "fetch.example") return {static_cast<const CNetAddr&>(addr1)};
            return {};
        };

        CService resolved_v6 = LookupNumeric(addnode_canon_str, Params().GetDefaultPort());
        addnode_canon_addr = CAddress{resolved_v6, FULL_SERVICES};

        FindCollidingPair();
        fetch_dest = ADDRMANCONN_FETCH_BY_NAME ? "fetch.example:" + std::to_string(addr1.GetPort()) : addr1.ToStringAddrPort();
        unauth_in_a1_svc = CService{static_cast<CNetAddr>(addr1), 40099};
    }

    ~Harness()
    {
        Destroy();
        CaptureMessage = [](const CAddress&, const std::string&, std::span<const unsigned char>, bool) {};
        CreateSock = [](int, int, int) -> std::unique_ptr<Sock> { return std::make_unique<ZeroSock>(); };
    }

    void FindCollidingPair()
    {
        AddrMan probe_am{*setup.m_node.netgroupman, true, 0};
        const uint256& key = probe_am.m_impl->nKey;
        const NetGroupManager& ngm = *setup.m_node.netgroupman;
        CNetAddr src1 = MakeIPv4(3, 1, 0, 1);
        CNetAddr src2 = MakeIPv4(3, 2, 0, 1);

        std::map<std::pair<int, int>, CAddress> by_tried;
        for (int b = 1; b <= 200; ++b) {
            for (int c = 1; c <= 10; ++c) {
                CAddress a{MakeSvc(11, static_cast<uint8_t>(b), static_cast<uint8_t>(c), 1, 8333), FULL_SERVICES};
                AddrInfo ai{a, src1};
                int tb = ai.GetTriedBucket(key, ngm);
                int tp = ai.GetBucketPosition(key, false, tb);
                by_tried.try_emplace({tb, tp}, a);
            }
        }
        bool found = false;
        for (int b = 1; b <= 200 && !found; ++b) {
            for (int c = 1; c <= 10 && !found; ++c) {
                CAddress a2{MakeSvc(12, static_cast<uint8_t>(b), static_cast<uint8_t>(c), 1, 8333), FULL_SERVICES};
                AddrInfo bi{a2, src2};
                int tb = bi.GetTriedBucket(key, ngm);
                int tp = bi.GetBucketPosition(key, false, tb);
                auto it = by_tried.find({tb, tp});
                if (it != by_tried.end()) {
                    AddrInfo ai{it->second, src1};
                    int nb1 = ai.GetNewBucket(key, src1, ngm);
                    int np1 = ai.GetBucketPosition(key, true, nb1);
                    int nb2 = bi.GetNewBucket(key, src2, ngm);
                    int np2 = bi.GetBucketPosition(key, true, nb2);
                    if (nb1 != nb2 || np1 != np2) {
                        addr1 = it->second;
                        addr2 = a2;
                        found = true;
                    }
                }
            }
        }

        std::set<std::pair<int, int>> used_new;
        {
            AddrInfo ai{addr1, src1};
            int nb = ai.GetNewBucket(key, src1, ngm);
            used_new.insert({nb, ai.GetBucketPosition(key, true, nb)});
            AddrInfo bi{addr2, src2};
            int nb2 = bi.GetNewBucket(key, src2, ngm);
            used_new.insert({nb2, bi.GetBucketPosition(key, true, nb2)});
        }
        fillers.clear();
        for (int k = 1; k <= 200 && fillers.size() < 8; ++k) {
            CAddress f{MakeSvc(2, static_cast<uint8_t>(k), 0, 1, 8333), FULL_SERVICES};
            CNetAddr sf = MakeIPv4(4, static_cast<uint8_t>(k), 0, 1);
            AddrInfo fi{f, sf};
            int nb = fi.GetNewBucket(key, sf, ngm);
            int np = fi.GetBucketPosition(key, true, nb);
            if (!used_new.contains({nb, np})) {
                used_new.insert({nb, np});
                fillers.push_back(f);
            }
        }
        addr_relay = CAddress{MakeSvc(1, 51, 0, 1, 8333), FULL_SERVICES};
        for (int k = 0; k <= 200; ++k) {
            CAddress cand{MakeSvc(1, 51, static_cast<uint8_t>(k), 1, 8333), FULL_SERVICES};
            AddrInfo ci{cand, static_cast<const CNetAddr&>(in1_svc)};
            int nb = ci.GetNewBucket(key, static_cast<const CNetAddr&>(in1_svc), ngm);
            int np = ci.GetBucketPosition(key, true, nb);
            if (!used_new.contains({nb, np})) {
                addr_relay = cand;
                break;
            }
        }
    }

    void ClockSet(std::chrono::seconds t)
    {
        now = t;
        SetMockTime(now);
    }

    void ClockAdd(std::chrono::seconds d)
    {
        now += d;
        SetMockTime(now);
    }

    void ClearStepFlags()
    {
        last_wired_by = "NONE";
    }

    void Destroy()
    {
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
        bm.reset();
        in1_id = -1;
        in2_id = -1;
        in3_id = -1;
        relay_net_key = 0;
    }

    void DeliverAndProcess(CNode& n, CSerializedNetMsg&& msg)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(msg));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16; ++i) {
            n.fPauseSend = false;
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    CSerializedNetMsg MakeVersion(ServiceFlags svcs)
    {
        CService me_svc = MakeSvc(127, 0, 0, 1, 8333);
        uint64_t nonce = 0x55550000ULL + (++nonce_seq);
        return NetMsg::Make(
            NetMsgType::VERSION,
            PROTOCOL_VERSION,
            static_cast<uint64_t>(svcs),
            static_cast<int64_t>(now.count()),
            static_cast<uint64_t>(LOCAL_SERVICES),
            CNetAddr::V1(me_svc),
            static_cast<uint64_t>(svcs),
            CNetAddr::V1(CService{}),
            nonce,
            std::string("/test/"),
            int32_t{0},
            true);
    }

    void HandshakeInbound(CNode& n)
    {
        DeliverAndProcess(n, MakeVersion(FULL_SERVICES));
        DeliverAndProcess(n, NetMsg::Make(NetMsgType::VERACK));
    }

    CNode* FindById(NodeId id) const
    {
        if (id < 0) return nullptr;
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            if (p->GetId() == id) return p;
        }
        return nullptr;
    }

    CNode* FindNode(ConnectionType ct, const CNetAddr& ip) const
    {
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            if (p->m_conn_type == ct && static_cast<const CNetAddr&>(p->addr) == ip) return p;
        }
        return nullptr;
    }

    void Reset()
    {
        Destroy();
        std::error_code ec;
        fs::remove(ban_file, ec);
        fs::remove(ban_json, ec);
        g_fail_connect = false;
        g_sent.clear();
        fListen = false;

        in1_relay = "IDLE";
        in2_relay = "IDLE";
        in3_relay = "IDLE";
        in1_sent_a3 = false;
        in2_a3_state = "NONE";
        in3_a1_relay = "IDLE";
        ClearStepFlags();

        ClockSet(std::chrono::seconds{BASE_TIME - 32 * 86400});
        bm = std::make_unique<BanMan>(ban_file, nullptr, BAN_DURATION);
        am = std::make_unique<AddrMan>(*setup.m_node.netgroupman, true, 0);

        for (size_t i = 0; i < fillers.size(); ++i) {
            CAddress f = fillers[i];
            f.nTime = NodeSeconds{now};
            am->Add({f}, MakeIPv4(4, static_cast<uint8_t>(i + 1), 0, 1));
        }

        CAddress a2_init = addr2;
        a2_init.nTime = NodeSeconds{now};
        am->Add({a2_init}, MakeIPv4(3, 2, 0, 1));

        ClockSet(std::chrono::seconds{BASE_TIME - 5 * 3600});
        CAddress a1_init = addr1;
        a1_init.nTime = NodeSeconds{now};
        am->Add({a1_init}, MakeIPv4(3, 1, 0, 1));
        am->Good(addr1);

        ClockSet(std::chrono::seconds{BASE_TIME});

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *am, *setup.m_node.netgroupman, Params());
        CConnman::Options opts;
        opts.m_local_services = LOCAL_SERVICES;
        opts.m_max_automatic_connections = 34;
        opts.m_banman = bm.get();
        opts.m_capture_messages = true;

        NetWhitelistPermissions wl3;
        wl3.m_subnet = CSubNet{static_cast<CNetAddr>(in3_svc)};
        wl3.m_flags = NetPermissionFlags::Addr;
        opts.vWhitelistedRangeIncoming.push_back(wl3);

        connman->Init(opts);
        connman->semOutbound = std::make_unique<std::counting_semaphore<>>(std::min(connman->m_max_automatic_outbound, connman->m_max_automatic_connections));
        connman->semAddnode = std::make_unique<std::counting_semaphore<>>(connman->m_max_addnode);
        connman->SetPeerConnectTimeout(std::chrono::hours{10000});
        peerman = PeerManager::make(*connman, *am, bm.get(), *setup.m_node.chainman, *setup.m_node.mempool, *setup.m_node.warnings, {});
        connman->SetMsgProc(peerman.get());
        setup.m_node.validation_signals->RegisterValidationInterface(peerman.get());

        if (enable_relay) {
            connman->CreateNodeFromAcceptedSocketPublic(std::make_unique<ZeroSock>(), NetPermissionFlags::None, CAddress{bind_clearnet, NODE_NONE}, CAddress{in1_svc, NODE_NONE});
            CNode* n1 = connman->TestNodes().back();
            in1_id = n1->GetId();
            relay_net_key = n1->m_network_key;
            HandshakeInbound(*n1);

            connman->CreateNodeFromAcceptedSocketPublic(std::make_unique<ZeroSock>(), NetPermissionFlags::None, CAddress{bind_clearnet, NODE_NONE}, CAddress{in2_svc, NODE_NONE});
            CNode* n2 = connman->TestNodes().back();
            in2_id = n2->GetId();
            HandshakeInbound(*n2);

            connman->CreateNodeFromAcceptedSocketPublic(std::make_unique<ZeroSock>(), NetPermissionFlags::None, CAddress{bind_clearnet, NODE_NONE}, CAddress{in3_svc, NODE_NONE});
            CNode* n3 = connman->TestNodes().back();
            in3_id = n3->GetId();
            HandshakeInbound(*n3);

            g_sent.clear();
        }
    }

    bool SentContainsFor(const CService& peer_svc, const CAddress& target) const
    {
        for (const auto& sw : g_sent) {
            if (static_cast<const CService&>(sw.peer_addr) != peer_svc) continue;
            if (sw.type != NetMsgType::ADDR && sw.type != NetMsgType::ADDRV2) continue;
            DataStream ds{sw.data};
            std::vector<CAddress> addrs;
            if (sw.type == NetMsgType::ADDRV2) {
                ds >> CAddress::V2_NETWORK(addrs);
            } else {
                ds >> CAddress::V1_NETWORK(addrs);
            }
            for (const auto& a : addrs) {
                if (static_cast<const CService&>(a) == static_cast<const CService&>(target)) return true;
            }
        }
        return false;
    }

    bool SentContainsAddr1For(const CService& peer_svc) const
    {
        return SentContainsFor(peer_svc, addr1);
    }

    bool CacheContainsAddr1() const
    {
        auto it = connman->m_addr_response_caches.find(relay_net_key);
        if (it == connman->m_addr_response_caches.end()) return false;
        for (const auto& a : it->second.m_addrs_response_cache) {
            if (static_cast<const CService&>(a) == static_cast<const CService&>(addr1)) return true;
        }
        return false;
    }

    void CmdSetBanA1()
    {
        ClearStepFlags();
        bm->Ban(static_cast<CNetAddr>(addr1), BAN_DURATION, false);
        connman->DisconnectNode(static_cast<CNetAddr>(addr1));
    }

    void CmdDiscA1()
    {
        ClearStepFlags();
        bm->Discourage(static_cast<CNetAddr>(addr1));
    }

    void CmdClearBanned()
    {
        ClearStepFlags();
        bm->ClearBanned();
    }

    void CmdIn1GetAddr()
    {
        ClearStepFlags();
        CNode* n1 = FindById(in1_id);
        if (!n1) return;
        DeliverAndProcess(*n1, NetMsg::Make(NetMsgType::GETADDR));
        in1_relay = CacheContainsAddr1() ? "QUEUED_A1" : "QUEUED_EMPTY";
    }

    void CmdFlushIn1()
    {
        ClearStepFlags();
        CNode* n1 = FindById(in1_id);
        if (!n1) return;
        g_sent.clear();
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n1);
        }
        in1_relay = "DONE";
        if (SentContainsAddr1For(in1_svc)) {
            last_wired_by = "IN1";
        }
    }

    void CmdIn2GetAddrFlush()
    {
        ClearStepFlags();
        CNode* n2 = FindById(in2_id);
        if (!n2) return;
        g_sent.clear();
        DeliverAndProcess(*n2, NetMsg::Make(NetMsgType::GETADDR));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n2);
        }
        in2_relay = "DONE";
        if (SentContainsAddr1For(in2_svc)) {
            last_wired_by = "IN2";
        }
    }

    void CmdIn3GetAddrFlush()
    {
        ClearStepFlags();
        CNode* n3 = FindById(in3_id);
        if (!n3) return;
        g_sent.clear();
        DeliverAndProcess(*n3, NetMsg::Make(NetMsgType::GETADDR));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n3);
        }
        in3_relay = "DONE";
        if (SentContainsAddr1For(in3_svc)) {
            last_wired_by = "IN3";
        }
    }

    void SendAddrFloodTo(NodeId id)
    {
        CNode* n = FindById(id);
        if (!n) return;
        std::vector<CAddress> batch;
        batch.reserve(300);
        CAddress a = addr_probe;
        a.nTime = NodeSeconds{std::chrono::seconds{BASE_TIME - 32 * 86400}};
        for (int i = 0; i < 300; ++i) {
            batch.push_back(a);
        }
        DeliverAndProcess(*n, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(batch)));
    }

    void CmdIn1Flood()
    {
        ClearStepFlags();
        SendAddrFloodTo(in1_id);
    }

    void CmdIn3Flood()
    {
        ClearStepFlags();
        SendAddrFloodTo(in3_id);
    }

    void CmdIn1SendFreshA3()
    {
        ClearStepFlags();
        CNode* n1 = FindById(in1_id);
        if (!n1) return;
        CNodeStateStats st1_before;
        uint64_t proc_before = (peerman->GetNodeStateStats(in1_id, st1_before)) ? st1_before.m_addr_processed : 0;
        CAddress a = addr_relay;
        a.nTime = NodeSeconds{now};
        std::vector<CAddress> one{a};
        DeliverAndProcess(*n1, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(one)));
        in1_sent_a3 = true;
        CNodeStateStats st1_after;
        uint64_t proc_after = (peerman->GetNodeStateStats(in1_id, st1_after)) ? st1_after.m_addr_processed : 0;
        CNodeStateStats st2;
        bool in2_en = (in2_id >= 0 && peerman->GetNodeStateStats(in2_id, st2) && st2.m_addr_relay_enabled);
        if (proc_after > proc_before && in2_en && in2_a3_state == "NONE") {
            in2_a3_state = "QUEUED";
        }
    }

    void CmdFlushIn2A3()
    {
        ClearStepFlags();
        CNode* n2 = FindById(in2_id);
        if (!n2) return;
        g_sent.clear();
        SetMockTime(now + 600s);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n2);
        }
        SetMockTime(now);
        if (SentContainsFor(in2_svc, addr_relay)) {
            in2_a3_state = "SENT";
        }
    }

    void CmdIn3SendFreshA1()
    {
        ClearStepFlags();
        CNode* n3 = FindById(in3_id);
        if (!n3) return;
        CNodeStateStats st3_before;
        uint64_t proc_before = (peerman->GetNodeStateStats(in3_id, st3_before)) ? st3_before.m_addr_processed : 0;
        CAddress a = addr1;
        a.nTime = NodeSeconds{now};
        std::vector<CAddress> one{a};
        DeliverAndProcess(*n3, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(one)));
        CNodeStateStats st3_after;
        uint64_t proc_after = (peerman->GetNodeStateStats(in3_id, st3_after)) ? st3_after.m_addr_processed : 0;
        if (proc_after > proc_before) {
            in3_a1_relay = "ACCEPTED";
            if (in1_relay == "QUEUED_EMPTY") {
                in1_relay = "QUEUED_A1";
            }
        } else {
            in3_a1_relay = "BLOCKED";
        }
    }

    void RunOutboundA2Version(ConnectionType ct, ServiceFlags svcs)
    {
        g_fail_connect = false;
        CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
        if (!grant) return;
        bool opened = connman->OpenNetworkConnection(addr2, false, std::move(grant), nullptr, ct, false, std::nullopt);
        if (!opened) return;
        CNode* n = FindNode(ct, addr2);
        if (!n) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
        DeliverAndProcess(*n, MakeVersion(svcs));
        n->fDisconnect = true;
        connman->DisconnectNodes();
    }

    void CmdFeelerA2Full()
    {
        ClearStepFlags();
        RunOutboundA2Version(ConnectionType::FEELER, FULL_SERVICES);
    }

    void CmdFeelerA2None()
    {
        ClearStepFlags();
        RunOutboundA2Version(ConnectionType::FEELER, NODE_NONE);
    }

    void CmdOutFullA2None()
    {
        ClearStepFlags();
        RunOutboundA2Version(ConnectionType::OUTBOUND_FULL_RELAY, NODE_NONE);
    }

    void CmdFeelerProbeA1Fail()
    {
        ClearStepFlags();
        auto [sel_addr, sel_last_try] = am->SelectTriedCollision();
        if (!sel_addr.IsValid()) return;
        g_fail_connect = true;
        CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
        if (grant) {
            connman->OpenNetworkConnection(sel_addr, true, std::move(grant), nullptr, ConnectionType::FEELER, false, std::nullopt);
        }
        g_fail_connect = false;
    }

    void CmdTick61()
    {
        ClearStepFlags();
        ClockAdd(61s);
    }

    void CmdTick40m()
    {
        ClearStepFlags();
        ClockAdd(2401s);
    }

    void CmdResolveColl()
    {
        ClearStepFlags();
        am->ResolveCollisions();
    }

    void CmdAcceptUnauthInA1()
    {
        ClearStepFlags();
        connman->CreateNodeFromAcceptedSocketPublic(std::make_unique<ZeroSock>(), NetPermissionFlags::None, CAddress{bind_clearnet, NODE_NONE}, CAddress{unauth_in_a1_svc, NODE_NONE});
    }

    void CmdOpenBlockA1()
    {
        ClearStepFlags();
        g_fail_connect = false;
        CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
        if (!grant) return;
        connman->OpenNetworkConnection(addr1, false, std::move(grant), nullptr, ConnectionType::BLOCK_RELAY, false, std::nullopt);
    }

    void CmdHandshakeBlockA1()
    {
        ClearStepFlags();
        CNode* blk = FindNode(ConnectionType::BLOCK_RELAY, addr1);
        if (!blk) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*blk);
        }
        DeliverAndProcess(*blk, MakeVersion(FULL_SERVICES));
        DeliverAndProcess(*blk, NetMsg::Make(NetMsgType::VERACK));
        std::vector<CAddress> one{addr_probe};
        one[0].nTime = NodeSeconds{now};
        DeliverAndProcess(*blk, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(one)));
        DeliverAndProcess(*blk, NetMsg::Make(NetMsgType::GETADDR));
    }

    void CmdMisbehaveBlockA1()
    {
        ClearStepFlags();
        CNode* blk = FindNode(ConnectionType::BLOCK_RELAY, addr1);
        if (!blk) return;
        DeliverAndProcess(*blk, NetMsg::Make(NetMsgType::SENDCMPCT, uint8_t{2}, uint64_t{2}));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*blk);
        }
    }

    void CmdNetInactive()
    {
        ClearStepFlags();
        connman->SetNetworkActive(false);
    }

    void CmdNetActive()
    {
        ClearStepFlags();
        connman->SetNetworkActive(true);
    }

    void CmdReapNodes()
    {
        ClearStepFlags();
        connman->DisconnectNodes();
    }

    void CmdQueueFetchA1()
    {
        ClearStepFlags();
        connman->AddAddrFetch(fetch_dest);
    }

    void CmdRunFetch()
    {
        ClearStepFlags();
        g_fail_connect = false;
        connman->ProcessAddrFetch();
    }

    void CmdAddNodeNonCanon()
    {
        ClearStepFlags();
        connman->AddNode(AddedNodeParams{addnode_noncanon_str, false});
    }

    void CmdAddNodeCanon()
    {
        ClearStepFlags();
        connman->AddNode(AddedNodeParams{addnode_canon_str, false});
    }

    void CmdRmAddNodeCanon()
    {
        ClearStepFlags();
        connman->RemoveAddedNode(addnode_canon_str);
    }

    void CmdRmAddNodeNonCanon()
    {
        ClearStepFlags();
        connman->RemoveAddedNode(addnode_noncanon_str);
    }

    Observed Observe() const
    {
        Observed o;
        o.banned_a1 = bm->IsBanned(addr1);
        o.disc_a1 = bm->IsDiscouraged(addr1);
        o.net_active = connman->GetNetworkActive();

        o.cache_state = "EMPTY";
        if (enable_relay) {
            auto it = connman->m_addr_response_caches.find(relay_net_key);
            if (it != connman->m_addr_response_caches.end()) {
                bool has = false;
                for (const auto& a : it->second.m_addrs_response_cache) {
                    if (static_cast<const CService&>(a) == static_cast<const CService&>(addr1)) {
                        has = true;
                        break;
                    }
                }
                o.cache_state = has ? "HAS_A1" : "NO_A1";
            }
        }
        o.in1_relay = in1_relay;
        o.in2_relay = in2_relay;
        o.in3_relay = in3_relay;

        o.in1_rate_ltd = false;
        o.in3_rate_state = "NONE";
        if (enable_relay) {
            CNodeStateStats st1;
            if (in1_id >= 0 && peerman->GetNodeStateStats(in1_id, st1)) {
                o.in1_rate_ltd = (st1.m_addr_rate_limited > 0);
            }
            CNodeStateStats st3;
            if (in3_id >= 0 && peerman->GetNodeStateStats(in3_id, st3)) {
                if (st3.m_addr_rate_limited > 0) {
                    o.in3_rate_state = "LIMITED";
                } else if (st3.m_addr_processed >= 300) {
                    o.in3_rate_state = "OK";
                }
            }
        }

        o.in1_sent_a3 = in1_sent_a3;
        {
            LOCK(am->m_impl->cs);
            o.a3_in_addrman = (am->m_impl->Find(addr_relay) != nullptr);
        }
        o.in2_a3_state = in2_a3_state;
        o.in3_a1_relay = in3_a1_relay;

        o.tried_owner = "A1";
        o.a2_svc = "FULL";
        o.a1_try_state = "UNTESTED";
        o.a1_good_fresh = false;
        o.coll_age = "NONE";
        {
            LOCK(am->m_impl->cs);
            nid_type id1 = -1;
            nid_type id2 = -1;
            AddrInfo* p1 = am->m_impl->Find(addr1, &id1);
            AddrInfo* p2 = am->m_impl->Find(addr2, &id2);
            if (p2 && p2->fInTried) {
                o.tried_owner = "A2";
            }
            if (p2 && p2->nServices == NODE_NONE) {
                o.a2_svc = "NONE";
            }
            const auto cur = NodeSeconds{now};
            if (p1) {
                auto try_age = cur - p1->m_last_try;
                if (try_age < 4h) {
                    o.a1_try_state = (try_age > 60s) ? "ATTEMPTED_GT60" : "ATTEMPTED_LT60";
                } else {
                    o.a1_try_state = "UNTESTED";
                }
                o.a1_good_fresh = (cur - p1->m_last_success < 4h);
            }
            if (p2 && am->m_impl->m_tried_collisions.contains(id2)) {
                auto cage = cur - p2->m_last_success;
                if (cage > 40min) {
                    o.coll_age = "GT40M";
                } else if (cage > 60s) {
                    o.coll_age = "GT60";
                } else {
                    o.coll_age = "LT60";
                }
            }
        }

        o.in_a1_conn = "OFF";
        o.blk_state = "OFF";
        o.blk_addr_relay = false;
        o.fetch_state = "OFF";
        {
            LOCK(connman->m_nodes_mutex);
            for (const CNode* p : connman->m_nodes) {
                if (static_cast<const CNetAddr&>(p->addr) != static_cast<const CNetAddr&>(addr1)) continue;
                if (p->m_conn_type == ConnectionType::INBOUND) {
                    o.in_a1_conn = p->fDisconnect ? "ZOMBIE_IN" : "UNAUTH_IN";
                } else if (p->m_conn_type == ConnectionType::BLOCK_RELAY) {
                    if (p->fDisconnect) {
                        o.blk_state = p->fSuccessfullyConnected ? "ZOMBIE_CONN" : "ZOMBIE_UNH";
                    } else {
                        o.blk_state = p->fSuccessfullyConnected ? "HANDSHAKED" : "UNHANDSHAKED";
                    }
                    CNodeStateStats stb;
                    if (peerman->GetNodeStateStats(p->GetId(), stb)) {
                        o.blk_addr_relay = stb.m_addr_relay_enabled;
                    }
                } else if (p->m_conn_type == ConnectionType::ADDR_FETCH) {
                    o.fetch_state = p->fDisconnect ? "ZOMBIE" : "LIVE";
                }
            }
        }

        o.already_conn_a1 = connman->AlreadyConnectedToAddressPublic(addr1);

        o.cur_anchors_has_a1 = false;
        for (const auto& a : connman->GetCurrentBlockRelayOnlyConns()) {
            if (static_cast<const CService&>(a) == static_cast<const CService&>(addr1)) {
                o.cur_anchors_has_a1 = true;
                break;
            }
        }

        o.saved_anchor_a1 = false;
        {
            LOCK(connman->m_anchors_mutex);
            for (const auto& a : connman->m_anchors) {
                if (static_cast<const CService&>(a) == static_cast<const CService&>(addr1)) {
                    o.saved_anchor_a1 = true;
                    break;
                }
            }
        }

        o.fetch_queued = false;
        {
            LOCK(connman->m_addr_fetches_mutex);
            for (const auto& s : connman->m_addr_fetches) {
                if (s == fetch_dest) {
                    o.fetch_queued = true;
                    break;
                }
            }
        }

        o.add_node_mode = "NONE";
        {
            LOCK(connman->m_added_nodes_mutex);
            for (const auto& p : connman->m_added_node_params) {
                if (p.m_added_node == addnode_canon_str) {
                    o.add_node_mode = "CANON";
                } else if (p.m_added_node == addnode_noncanon_str) {
                    o.add_node_mode = "NONCANON";
                }
            }
        }
        o.add_node_contained = connman->AddedNodesContain(addnode_canon_addr);

        o.last_wired_by = last_wired_by;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "SetBanA1") == 0) { CmdSetBanA1(); return true; }
        if (std::strcmp(act, "DiscourageA1") == 0) { CmdDiscA1(); return true; }
        if (std::strcmp(act, "ClearBanned") == 0) { CmdClearBanned(); return true; }
        if (std::strcmp(act, "In1GetAddr") == 0) { CmdIn1GetAddr(); return true; }
        if (std::strcmp(act, "FlushIn1Addr") == 0) { CmdFlushIn1(); return true; }
        if (std::strcmp(act, "In2GetAddrAndFlush") == 0) { CmdIn2GetAddrFlush(); return true; }
        if (std::strcmp(act, "In3GetAddrAndFlush") == 0) { CmdIn3GetAddrFlush(); return true; }
        if (std::strcmp(act, "In1AddrFlood") == 0) { CmdIn1Flood(); return true; }
        if (std::strcmp(act, "In3AddrFlood") == 0) { CmdIn3Flood(); return true; }
        if (std::strcmp(act, "In1SendFreshA3") == 0) { CmdIn1SendFreshA3(); return true; }
        if (std::strcmp(act, "FlushIn2A3") == 0) { CmdFlushIn2A3(); return true; }
        if (std::strcmp(act, "In3SendFreshA1") == 0) { CmdIn3SendFreshA1(); return true; }
        if (std::strcmp(act, "FeelerA2Full") == 0) { CmdFeelerA2Full(); return true; }
        if (std::strcmp(act, "FeelerA2None") == 0) { CmdFeelerA2None(); return true; }
        if (std::strcmp(act, "OutFullA2None") == 0) { CmdOutFullA2None(); return true; }
        if (std::strcmp(act, "FeelerProbeA1Fail") == 0) { CmdFeelerProbeA1Fail(); return true; }
        if (std::strcmp(act, "Tick61s") == 0) { CmdTick61(); return true; }
        if (std::strcmp(act, "Tick40m") == 0) { CmdTick40m(); return true; }
        if (std::strcmp(act, "ResolveCollisions") == 0) { CmdResolveColl(); return true; }
        if (std::strcmp(act, "AcceptUnauthInA1") == 0) { CmdAcceptUnauthInA1(); return true; }
        if (std::strcmp(act, "OpenBlockA1") == 0) { CmdOpenBlockA1(); return true; }
        if (std::strcmp(act, "HandshakeBlockA1") == 0) { CmdHandshakeBlockA1(); return true; }
        if (std::strcmp(act, "MisbehaveBlockA1") == 0) { CmdMisbehaveBlockA1(); return true; }
        if (std::strcmp(act, "SetNetInactive") == 0) { CmdNetInactive(); return true; }
        if (std::strcmp(act, "SetNetActive") == 0) { CmdNetActive(); return true; }
        if (std::strcmp(act, "ReapNodes") == 0) { CmdReapNodes(); return true; }
        if (std::strcmp(act, "QueueAddrFetchA1") == 0) { CmdQueueFetchA1(); return true; }
        if (std::strcmp(act, "RunProcessAddrFetch") == 0) { CmdRunFetch(); return true; }
        if (std::strcmp(act, "AddNodeNonCanon") == 0) { CmdAddNodeNonCanon(); return true; }
        if (std::strcmp(act, "AddNodeCanon") == 0) { CmdAddNodeCanon(); return true; }
        if (std::strcmp(act, "RemoveAddNodeCanon") == 0) { CmdRmAddNodeCanon(); return true; }
        if (std::strcmp(act, "RemoveAddNodeNonCanon") == 0) { CmdRmAddNodeNonCanon(); return true; }
        return false;
    }
};

struct VarIdx {
    int bannedA1, discA1, netActive, cacheState;
    int in1Relay, in2Relay, in3Relay, in1RateLtd, in3RateState;
    int in1SentA3, a3InAddrman, in2A3State, in3A1Relay;
    int triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge;
    int inA1Conn, alreadyConnA1, blkState, blkAddrRelay;
    int curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState;
    int addNodeMode, addNodeContained;
    int lastWiredBy;
};

Harness* g_core = nullptr;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void on_exit_cleanup()
{
    if (!tlac_common::is_bfs_mode() && tlac_common::env_flag("TLAC_STATS", false) && g_total_runs > 0) {
        uint64_t max_d = 0, cum = 0, med = 0;
        uint64_t half = (g_total_runs + 1) / 2;
        for (size_t i = 0; i < g_depth_hist.size(); ++i) {
            if (g_depth_hist[i] > 0) max_d = i;
            if (cum < half && cum + g_depth_hist[i] >= half) med = i;
            cum += g_depth_hist[i];
        }
        std::fprintf(stderr, "TLAC_STATS runs=%llu median_depth=%llu max_depth=%llu\n",
                     (unsigned long long)g_total_runs, (unsigned long long)med, (unsigned long long)max_d);
        tlac_fuzz_stats_report(stderr);
    }
    delete g_core;
    g_core = nullptr;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    g_core = new Harness();

    tlac_common::init_model();
    if (tlac_fuzz_nvars() > 64) std::abort();

    g_v.bannedA1 = tlac_common::var_index("bannedA1");
    g_v.discA1 = tlac_common::var_index("discA1");
    g_v.netActive = tlac_common::var_index("netActive");
    g_v.cacheState = tlac_common::var_index("cacheState");
    g_v.in1Relay = tlac_common::var_index("in1Relay");
    g_v.in2Relay = tlac_common::var_index("in2Relay");
    g_v.in3Relay = tlac_common::var_index("in3Relay");
    g_v.in1RateLtd = tlac_common::var_index("in1RateLtd");
    g_v.in3RateState = tlac_common::var_index("in3RateState");
    g_v.in1SentA3 = tlac_common::var_index("in1SentA3");
    g_v.a3InAddrman = tlac_common::var_index("a3InAddrman");
    g_v.in2A3State = tlac_common::var_index("in2A3State");
    g_v.in3A1Relay = tlac_common::var_index("in3A1Relay");
    g_v.triedOwner = tlac_common::var_index("triedOwner");
    g_v.a2Svc = tlac_common::var_index("a2Svc");
    g_v.a1TryState = tlac_common::var_index("a1TryState");
    g_v.a1GoodFresh = tlac_common::var_index("a1GoodFresh");
    g_v.collAge = tlac_common::var_index("collAge");
    g_v.inA1Conn = tlac_common::var_index("inA1Conn");
    g_v.alreadyConnA1 = tlac_common::var_index("alreadyConnA1");
    g_v.blkState = tlac_common::var_index("blkState");
    g_v.blkAddrRelay = tlac_common::var_index("blkAddrRelay");
    g_v.curAnchorsHasA1 = tlac_common::var_index("curAnchorsHasA1");
    g_v.savedAnchorA1 = tlac_common::var_index("savedAnchorA1");
    g_v.fetchQueued = tlac_common::var_index("fetchQueued");
    g_v.fetchState = tlac_common::var_index("fetchState");
    g_v.addNodeMode = tlac_common::var_index("addNodeMode");
    g_v.addNodeContained = tlac_common::var_index("addNodeContained");
    g_v.lastWiredBy = tlac_common::var_index("lastWiredBy");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    using namespace tlac_common;
    std::array<tlac_v, 64> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    bool m_ban = as_bool(vs[g_v.bannedA1]);
    bool m_disc = as_bool(vs[g_v.discA1]);
    bool m_net = as_bool(vs[g_v.netActive]);
    std::string m_cs = as_str(vs[g_v.cacheState]);
    std::string m_i1r = as_str(vs[g_v.in1Relay]);
    std::string m_i2r = as_str(vs[g_v.in2Relay]);
    std::string m_i3r = as_str(vs[g_v.in3Relay]);
    bool m_i1rl = as_bool(vs[g_v.in1RateLtd]);
    std::string m_i3rs = as_str(vs[g_v.in3RateState]);
    bool m_i1s3 = as_bool(vs[g_v.in1SentA3]);
    bool m_a3am = as_bool(vs[g_v.a3InAddrman]);
    std::string m_i2a3 = as_str(vs[g_v.in2A3State]);
    std::string m_i3a1 = as_str(vs[g_v.in3A1Relay]);
    std::string m_to = as_str(vs[g_v.triedOwner]);
    std::string m_a2s = as_str(vs[g_v.a2Svc]);
    std::string m_a1t = as_str(vs[g_v.a1TryState]);
    bool m_a1g = as_bool(vs[g_v.a1GoodFresh]);
    std::string m_ca = as_str(vs[g_v.collAge]);
    std::string m_iac = as_str(vs[g_v.inA1Conn]);
    bool m_ac = as_bool(vs[g_v.alreadyConnA1]);
    std::string m_bs = as_str(vs[g_v.blkState]);
    bool m_bar = as_bool(vs[g_v.blkAddrRelay]);
    bool m_cha = as_bool(vs[g_v.curAnchorsHasA1]);
    bool m_saa = as_bool(vs[g_v.savedAnchorA1]);
    bool m_fq = as_bool(vs[g_v.fetchQueued]);
    std::string m_fs = as_str(vs[g_v.fetchState]);
    std::string m_anm = as_str(vs[g_v.addNodeMode]);
    bool m_anc = as_bool(vs[g_v.addNodeContained]);
    std::string m_lwb = as_str(vs[g_v.lastWiredBy]);

    if (m_ban != c.banned_a1 || m_disc != c.disc_a1 || m_net != c.net_active ||
        m_cs != c.cache_state || m_i1r != c.in1_relay || m_i2r != c.in2_relay ||
        m_i3r != c.in3_relay || m_i1rl != c.in1_rate_ltd || m_i3rs != c.in3_rate_state ||
        m_i1s3 != c.in1_sent_a3 || m_a3am != c.a3_in_addrman ||
        m_i2a3 != c.in2_a3_state || m_i3a1 != c.in3_a1_relay ||
        m_to != c.tried_owner || m_a2s != c.a2_svc || m_a1t != c.a1_try_state ||
        m_a1g != c.a1_good_fresh || m_ca != c.coll_age || m_iac != c.in_a1_conn ||
        m_ac != c.already_conn_a1 || m_bs != c.blk_state || m_bar != c.blk_addr_relay ||
        m_cha != c.cur_anchors_has_a1 || m_saa != c.saved_anchor_a1 ||
        m_fq != c.fetch_queued || m_fs != c.fetch_state ||
        m_anm != c.add_node_mode || m_anc != c.add_node_contained ||
        m_lwb != c.last_wired_by) {
        return mismatch(
            abort_on_mismatch,
            "addrmanconn step %zu (%s): mismatch "
            "model=(ban=%d%d net=%d cache=%s rel=%s/%s/%s rl=%d/%s push=%d/%d/%s/%s tr=%s/%s/%s/%d/%s in=%s/%d blk=%s/%d/%d/%d fch=%d/%s an=%s/%d last=%s) "
            "core=(ban=%d%d net=%d cache=%s rel=%s/%s/%s rl=%d/%s push=%d/%d/%s/%s tr=%s/%s/%s/%d/%s in=%s/%d blk=%s/%d/%d/%d fch=%d/%s an=%s/%d last=%s)",
            step, act,
            (int)m_ban, (int)m_disc, (int)m_net, m_cs.c_str(),
            m_i1r.c_str(), m_i2r.c_str(), m_i3r.c_str(), (int)m_i1rl, m_i3rs.c_str(),
            (int)m_i1s3, (int)m_a3am, m_i2a3.c_str(), m_i3a1.c_str(),
            m_to.c_str(), m_a2s.c_str(), m_a1t.c_str(), (int)m_a1g, m_ca.c_str(),
            m_iac.c_str(), (int)m_ac, m_bs.c_str(), (int)m_bar, (int)m_cha, (int)m_saa,
            (int)m_fq, m_fs.c_str(), m_anm.c_str(), (int)m_anc,
            m_lwb.c_str(),
            (int)c.banned_a1, (int)c.disc_a1, (int)c.net_active, c.cache_state.c_str(),
            c.in1_relay.c_str(), c.in2_relay.c_str(), c.in3_relay.c_str(), (int)c.in1_rate_ltd, c.in3_rate_state.c_str(),
            (int)c.in1_sent_a3, (int)c.a3_in_addrman, c.in2_a3_state.c_str(), c.in3_a1_relay.c_str(),
            c.tried_owner.c_str(), c.a2_svc.c_str(), c.a1_try_state.c_str(), (int)c.a1_good_fresh, c.coll_age.c_str(),
            c.in_a1_conn.c_str(), (int)c.already_conn_a1, c.blk_state.c_str(), (int)c.blk_addr_relay, (int)c.cur_anchors_has_a1, (int)c.saved_anchor_a1,
            (int)c.fetch_queued, c.fetch_state.c_str(), c.add_node_mode.c_str(), (int)c.add_node_contained,
            c.last_wired_by.c_str());
    }
    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    g_core->Reset();
    return c->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    if (!g_core->ApplyAction(act)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        return TLAC_BFS_CB_STOP;
    }
    return c->record_check(check_refinement(g_core->Observe(), step_idx, act, false));
}

int run_bfs_mode()
{
    tlac_common::BfsStats ctx{};
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->Reset();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) {
                std::fprintf(stderr, "unknown action: %s\n", act);
                std::abort();
            }
            check_refinement(g_core->Observe(), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
