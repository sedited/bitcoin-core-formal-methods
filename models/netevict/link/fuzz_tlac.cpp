#include "../../../tools/fuzz_tlac_common.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <tuple>

#include <addrman.h>
#include <addrman_impl.h>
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
#include <net.h>
#undef private
#undef protected

#include <netmessagemaker.h>
#include <net_processing.h>
#include <validation.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>

#ifndef NETEVICT_SLOT4_PERM
#define NETEVICT_SLOT4_PERM "NONE"
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"netevict_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;

constexpr ServiceFlags PEER_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr ServiceFlags LOCAL_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS | NODE_P2P_V2)};
constexpr int64_t BASE_TIME = 1700000000;
constexpr int64_t BAN_DURATION = 100 * 86400;
constexpr size_t MAX_STEPS = 200;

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
    std::array<std::string, 5> in_st;
    std::array<bool, 5> in_pr{};
    std::vector<int> in_ord;
    bool in3_tx{false};
    std::array<bool, 4> banned{};
    std::array<bool, 5> disc{};
    std::string out_st;
    std::string out_kd;
    std::string rec_kd;
    std::string grant_s;
    std::string am_tab;
    int am_att{0};
    int last_drop{0};
    int last_evict{0};
    bool last_am_refresh{false};
};

struct Harness {
    TestingSetup setup;
    fs::path ban_file;
    fs::path ban_json;
    FileGuard guard;
    std::string slot4_perm{NETEVICT_SLOT4_PERM};
    std::array<CNetAddr, 5> slot_ip;
    std::array<CService, 5> slot_in_addr;
    CAddress out_addr;
    CService bind_clearnet;
    CService bind_onion;

    std::unique_ptr<BanMan> bm;
    std::unique_ptr<AddrMan> am;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;

    std::set<NodeId> filler_ids;
    std::vector<CService> top4_addrs;
    std::vector<CService> rest16_addrs;
    int base_out_permits{0};
    int base_man_permits{0};
    std::chrono::seconds now{BASE_TIME};
    uint64_t nonce_seq{1};

    int last_drop_slot{0};
    int last_evict_slot{0};
    bool last_am_refresh{false};

    Harness()
        : setup(ChainType::REGTEST, TestOpts{.extra_args = {"-nodebuglogfile"}})
    {
        const char* tmp_env = std::getenv("TMPDIR");
        fs::path tmp_dir = fs::PathFromString((tmp_env && *tmp_env) ? tmp_env : "/tmp");
        ban_file = tmp_dir / fs::PathFromString("netevict_fuzz_ban_" + std::to_string(getpid()));
        ban_json = fs::PathFromString(ban_file.utf8string() + ".json");
        guard = FileGuard{ban_file, ban_json};

        CreateSock = [](int, int, int) { return std::make_unique<ZeroSock>(); };

        bind_clearnet = MakeSvc(127, 0, 0, 1, 8333);
        bind_onion = MakeSvc(127, 0, 0, 1, 9051);
        out_addr = CAddress{MakeSvc(1, 1, 0, 1, 8333), PEER_SERVICES};

        Configure(slot4_perm);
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

    void Configure(const std::string& s4)
    {
        slot4_perm = s4;
        slot_ip[1] = MakeIPv4(1, 1, 0, 1);
        slot_ip[2] = MakeIPv4(1, 2, 0, 1);
        slot_ip[3] = MakeIPv4(1, 3, 0, 1);
        slot_ip[4] = (slot4_perm == "ONION") ? MakeIPv4(127, 0, 0, 1) : MakeIPv4(1, 4, 0, 1);
        for (int i = 1; i <= 4; ++i) {
            slot_in_addr[i] = CService{slot_ip[i], static_cast<uint16_t>(40000 + i)};
        }

        AddrMan tmp_am{*setup.m_node.netgroupman, true, 0};
        ConnmanTestMsg probe{0x1337, 0x1337, tmp_am, *setup.m_node.netgroupman, Params()};
        uint64_t max_mod = 0;
        for (int i = 1; i <= 4; ++i) {
            max_mod = std::max(max_mod, probe.CalculateKeyedNetGroup(slot_ip[i]));
        }
        std::vector<std::pair<uint64_t, CService>> cands;
        for (uint16_t b1 = 20; b1 <= 25; ++b1) {
            for (uint16_t k = 1; k <= 240; ++k) {
                CService sv = MakeSvc(static_cast<uint8_t>(b1), static_cast<uint8_t>(k), 0, 1, 41000);
                cands.emplace_back(probe.CalculateKeyedNetGroup(sv), sv);
            }
        }
        std::sort(cands.begin(), cands.end(), [](const auto& a, const auto& b) { return a.first > b.first; });
        top4_addrs.clear();
        rest16_addrs.clear();
        for (const auto& [ng, sv] : cands) {
            if (top4_addrs.size() < 4 && ng > max_mod) {
                top4_addrs.push_back(sv);
            } else if (rest16_addrs.size() < 16) {
                rest16_addrs.push_back(sv);
            }
            if (top4_addrs.size() == 4 && rest16_addrs.size() == 16) break;
        }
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
        filler_ids.clear();
    }

    void Reset()
    {
        Destroy();
        std::error_code ec;
        fs::remove(ban_file, ec);
        fs::remove(ban_json, ec);

        now = std::chrono::seconds{BASE_TIME};
        SetMockTime(now);
        last_drop_slot = 0;
        last_evict_slot = 0;
        last_am_refresh = false;

        bm = std::make_unique<BanMan>(ban_file, nullptr, BAN_DURATION);
        am = std::make_unique<AddrMan>(*setup.m_node.netgroupman, true, 0);
        CAddress init_a = out_addr;
        init_a.nTime = NodeSeconds{now - 3600s};
        am->Add({init_a}, MakeIPv4(3, 1, 0, 1));

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *am, *setup.m_node.netgroupman, Params());
        CConnman::Options opts;
        opts.m_local_services = LOCAL_SERVICES;
        opts.m_max_automatic_connections = 34;
        opts.m_full_relay_inbound_percent = 90;
        opts.m_banman = bm.get();
        opts.onion_binds = {bind_onion};

        NetWhitelistPermissions wl2;
        wl2.m_subnet = CSubNet{slot_ip[2]};
        wl2.m_flags = NetPermissionFlags::Download;
        opts.vWhitelistedRangeIncoming.push_back(wl2);

        NetWhitelistPermissions wl3;
        wl3.m_subnet = CSubNet{slot_ip[3]};
        wl3.m_flags = NetPermissionFlags::Implicit;
        opts.vWhitelistedRangeIncoming.push_back(wl3);

        if (slot4_perm == "NOBAN" || slot4_perm == "ONION") {
            NetWhitelistPermissions wl4;
            wl4.m_subnet = CSubNet{slot_ip[4]};
            wl4.m_flags = NetPermissionFlags::NoBan;
            opts.vWhitelistedRangeIncoming.push_back(wl4);
        }

        connman->Init(opts);
        connman->semOutbound = std::make_unique<std::counting_semaphore<>>(std::min(connman->m_max_automatic_outbound, connman->m_max_automatic_connections));
        connman->semAddnode = std::make_unique<std::counting_semaphore<>>(connman->m_max_addnode);
        connman->SetPeerConnectTimeout(std::chrono::hours{10000});
        peerman = PeerManager::make(*connman, *am, bm.get(), *setup.m_node.chainman, *setup.m_node.mempool, *setup.m_node.warnings, {});
        connman->SetMsgProc(peerman.get());
        setup.m_node.validation_signals->RegisterValidationInterface(peerman.get());

        auto add_filler = [&](const CService& sv, NodeClock::duration ping, std::chrono::seconds ltx, std::chrono::seconds lblk) {
            Clock(1s);
            connman->CreateNodeFromAcceptedSocket(std::make_unique<ZeroSock>(), NetPermissionFlags::None, bind_clearnet, sv);
            LOCK(connman->m_nodes_mutex);
            CNode* f = connman->m_nodes.back();
            f->m_relays_txs = true;
            f->m_has_all_wanted_services = false;
            f->m_min_ping_time = ping;
            f->m_last_tx_time = ltx;
            f->m_last_block_time = lblk;
            filler_ids.insert(f->GetId());
        };

        for (int i = 0; i < 4; ++i) {
            add_filler(top4_addrs[i], NodeClock::duration::max(), 0s, 0s);
        }
        for (int i = 0; i < 8; ++i) {
            add_filler(rest16_addrs[i], 1us, 0s, 0s);
        }
        for (int i = 8; i < 12; ++i) {
            add_filler(rest16_addrs[i], NodeClock::duration::max(), 1000s, 0s);
        }
        for (int i = 12; i < 16; ++i) {
            add_filler(rest16_addrs[i], NodeClock::duration::max(), 0s, 1000s);
        }

        base_out_permits = CountPermits(*connman->semOutbound);
        base_man_permits = CountPermits(*connman->semAddnode);
        Clock(1s);
    }

    int SlotOfInbound(const CNode* p) const
    {
        if (!p || !p->IsInboundConn()) return 0;
        if (filler_ids.contains(p->GetId())) return 0;
        for (int s = 1; s <= 4; ++s) {
            if (p->addr == slot_in_addr[s]) return s;
        }
        return 0;
    }

    CNode* FindInbound(int s)
    {
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            if (SlotOfInbound(p) == s) return p;
        }
        return nullptr;
    }

    CNode* FindOutbound()
    {
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            if (!p->IsInboundConn()) return p;
        }
        return nullptr;
    }

    int64_t GetAddrManNTime()
    {
        for (bool tried : {false, true}) {
            for (const auto& [ai, pos] : am->GetEntries(tried)) {
                if (static_cast<CService>(ai) == static_cast<CService>(out_addr)) {
                    return TicksSinceEpoch<std::chrono::seconds>(ai.nTime);
                }
            }
        }
        return 0;
    }

    void DeliverV1(CNode& node, CSerializedNetMsg&& msg)
    {
        V1Transport v1{node.GetId()};
        v1.SetMessageToSend(msg);
        bool complete{false};
        while (true) {
            const auto& [bytes, _more, _type] = v1.GetBytesToSend(false);
            if (bytes.empty()) break;
            connman->NodeReceiveMsgBytes(node, bytes, complete);
            v1.MarkBytesSent(bytes.size());
        }
        LOCK(NetEventsInterface::g_msgproc_mutex);
        node.fPauseSend = false;
        while (!node.fDisconnect && connman->ProcessMessagesOnce(node)) {}
    }

    CSerializedNetMsg MakeVersion(bool relay)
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
            uint64_t{0xdeadbeef0000ULL + (++nonce_seq)},
            std::string{},
            int32_t{0},
            relay);
    }

    void ClearLast()
    {
        last_drop_slot = 0;
        last_evict_slot = 0;
        last_am_refresh = false;
    }

    void CmdAccept(int s)
    {
        ClearLast();
        std::array<bool, 5> was_live{};
        {
            LOCK(connman->m_nodes_mutex);
            for (CNode* p : connman->m_nodes) {
                int sl = SlotOfInbound(p);
                if (sl && !p->fDisconnect) was_live[sl] = true;
            }
        }
        Clock(1s);
        const CService& bnd = (s == 4 && slot4_perm == "ONION") ? bind_onion : bind_clearnet;
        connman->CreateNodeFromAcceptedSocket(std::make_unique<ZeroSock>(), NetPermissionFlags::None, bnd, slot_in_addr[s]);
        if (!FindInbound(s)) {
            last_drop_slot = s;
            return;
        }
        LOCK(connman->m_nodes_mutex);
        for (CNode* p : connman->m_nodes) {
            int sl = SlotOfInbound(p);
            if (sl && was_live[sl] && p->fDisconnect) {
                last_evict_slot = sl;
                break;
            }
        }
    }

    void CmdMisbehaveIn(int s)
    {
        ClearLast();
        CNode* p = FindInbound(s);
        if (!p) return;
        peerman->UnitTestMisbehaving(p->GetId());
        LOCK(NetEventsInterface::g_msgproc_mutex);
        peerman->SendMessages(*p);
    }

    void CmdIn3VersionTx()
    {
        ClearLast();
        CNode* p = FindInbound(3);
        if (!p) return;
        DeliverV1(*p, MakeVersion(true));
        connman->FlushSendBuffer(*p);
    }

    void CmdSetBan1()
    {
        ClearLast();
        bm->Ban(slot_ip[1], BAN_DURATION, false);
        connman->DisconnectNode(slot_ip[1]);
    }

    void CmdBan(int idx)
    {
        ClearLast();
        bm->Ban(slot_ip[idx], BAN_DURATION, false);
        connman->DisconnectNode(slot_ip[idx]);
    }

    void CmdClearBanned()
    {
        ClearLast();
        bm->ClearBanned();
    }

    void CmdOpenOut(const std::string& kind)
    {
        ClearLast();
        Clock(1s);
        if (kind == "FULL") {
            CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
            connman->OpenNetworkConnection(out_addr, true, std::move(grant), nullptr, ConnectionType::OUTBOUND_FULL_RELAY, true, std::nullopt);
        } else if (kind == "BLOCK") {
            CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
            connman->OpenNetworkConnection(out_addr, true, std::move(grant), nullptr, ConnectionType::BLOCK_RELAY, false, std::nullopt);
        } else if (kind == "MANUAL") {
            CountingSemaphoreGrant<> grant(*connman->semAddnode, true);
            const std::string dest = out_addr.ToStringAddrPort();
            connman->OpenNetworkConnection(CAddress{CService{}, NODE_NONE}, false, std::move(grant), dest.c_str(), ConnectionType::MANUAL, true, std::nullopt);
        }
    }

    void CmdSendV2()
    {
        ClearLast();
        CNode* p = FindOutbound();
        if (!p) return;
        LOCK(p->cs_vSend);
        connman->SocketSendData(*p);
    }

    void CmdRemoteEofOut()
    {
        ClearLast();
        CNode* p = FindOutbound();
        if (!p) return;
        p->CloseSocketDisconnect();
    }

    void CmdOutHandshake()
    {
        ClearLast();
        CNode* p = FindOutbound();
        if (!p) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p);
        }
        connman->FlushSendBuffer(*p);
        Clock(1s);
        DeliverV1(*p, MakeVersion(true));
        connman->FlushSendBuffer(*p);
        DeliverV1(*p, NetMsg::Make(NetMsgType::VERACK));
        connman->FlushSendBuffer(*p);
    }

    void CmdMisbehaveOut()
    {
        ClearLast();
        CNode* p = FindOutbound();
        if (!p) return;
        peerman->UnitTestMisbehaving(p->GetId());
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p);
        }
        connman->FlushSendBuffer(*p);
    }

    void CmdCleanDiscOut()
    {
        ClearLast();
        CNode* p = FindOutbound();
        if (!p) return;
        p->fDisconnect = true;
    }

    void CmdDisconnectNodes()
    {
        ClearLast();
        Clock(1260s);
        int64_t before_t = GetAddrManNTime();
        connman->DisconnectNodes();
        int64_t after_t = GetAddrManNTime();
        last_am_refresh = (after_t > before_t);
    }

    void CmdPerformReconn()
    {
        ClearLast();
        Clock(1s);
        connman->PerformReconnections();
    }

    static std::string KindStr(ConnectionType ct)
    {
        switch (ct) {
        case ConnectionType::OUTBOUND_FULL_RELAY: return "FULL";
        case ConnectionType::BLOCK_RELAY: return "BLOCK";
        case ConnectionType::MANUAL: return "MANUAL";
        default: return "NONE";
        }
    }

    Observed Observe()
    {
        Observed o;
        o.in_st = {"OFF", "OFF", "OFF", "OFF", "OFF"};
        std::vector<std::tuple<NodeClock::time_point, NodeId, int>> ord;
        CNode* out_p = nullptr;
        {
            LOCK(connman->m_nodes_mutex);
            for (CNode* p : connman->m_nodes) {
                if (p->IsInboundConn()) {
                    int s = SlotOfInbound(p);
                    if (s) {
                        o.in_st[s] = p->fDisconnect ? "ZOMBIE" : "LIVE";
                        o.in_pr[s] = p->m_prefer_evict;
                        if (s == 3) o.in3_tx = p->m_relays_txs.load();
                        ord.emplace_back(p->m_connected, p->GetId(), s);
                    }
                } else {
                    out_p = p;
                }
            }
        }
        std::sort(ord.begin(), ord.end());
        for (const auto& t : ord) {
            o.in_ord.push_back(std::get<2>(t));
        }

        for (int i = 1; i <= 3; ++i) o.banned[i] = bm->IsBanned(slot_ip[i]);
        for (int i = 1; i <= 4; ++i) o.disc[i] = bm->IsDiscouraged(slot_ip[i]);

        o.out_st = "OFF";
        o.out_kd = "NONE";
        if (out_p) {
            o.out_kd = KindStr(out_p->m_conn_type);
            bool is_v2 = out_p->m_transport->GetInfo().transport_type != TransportProtocolType::V1;
            bool reconn = out_p->m_transport->ShouldReconnectV1();
            if (out_p->fDisconnect) {
                if (out_p->fSuccessfullyConnected) o.out_st = "ZOMBIE_CONN";
                else if (reconn) o.out_st = "ZOMBIE_V2SENT";
                else o.out_st = "ZOMBIE_RAW";
            } else if (out_p->fSuccessfullyConnected) {
                o.out_st = "CONNECTED";
            } else if (is_v2) {
                o.out_st = reconn ? "V2_SENT" : "V2_WAIT";
            } else {
                o.out_st = "V1_OPEN";
            }
        }

        o.rec_kd = "NONE";
        {
            LOCK(connman->m_reconnections_mutex);
            if (!connman->m_reconnections.empty()) {
                o.rec_kd = KindStr(connman->m_reconnections.front().conn_type);
            }
        }

        int out_held = base_out_permits - CountPermits(*connman->semOutbound);
        int man_held = base_man_permits - CountPermits(*connman->semAddnode);
        o.grant_s = "NONE";
        if (out_held + man_held > 1) o.grant_s = "LEAK";
        else if (man_held == 1) o.grant_s = "MANUAL";
        else if (out_held == 1) o.grant_s = "OUTBOUND";

        o.am_tab = "NEW";
        o.am_att = 0;
        for (bool tried : {false, true}) {
            for (const auto& [ai, pos] : am->GetEntries(tried)) {
                if (static_cast<CService>(ai) == static_cast<CService>(out_addr)) {
                    o.am_tab = tried ? "TRIED" : "NEW";
                    o.am_att = std::min(ai.nAttempts, 2);
                }
            }
        }
        o.last_drop = last_drop_slot;
        o.last_evict = last_evict_slot;
        o.last_am_refresh = last_am_refresh;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "AcceptIn1") == 0) { CmdAccept(1); return true; }
        if (std::strcmp(act, "AcceptIn2") == 0) { CmdAccept(2); return true; }
        if (std::strcmp(act, "AcceptIn3") == 0) { CmdAccept(3); return true; }
        if (std::strcmp(act, "AcceptIn4") == 0) { CmdAccept(4); return true; }
        if (std::strcmp(act, "MisbehaveIn1") == 0) { CmdMisbehaveIn(1); return true; }
        if (std::strcmp(act, "MisbehaveIn2") == 0) { CmdMisbehaveIn(2); return true; }
        if (std::strcmp(act, "MisbehaveIn3") == 0) { CmdMisbehaveIn(3); return true; }
        if (std::strcmp(act, "MisbehaveIn4") == 0) { CmdMisbehaveIn(4); return true; }
        if (std::strcmp(act, "In3SendVersionTxRelay") == 0) { CmdIn3VersionTx(); return true; }
        if (std::strcmp(act, "SetBan1") == 0) { CmdSetBan1(); return true; }
        if (std::strcmp(act, "Ban2") == 0) { CmdBan(2); return true; }
        if (std::strcmp(act, "Ban3") == 0) { CmdBan(3); return true; }
        if (std::strcmp(act, "ClearBanned") == 0) { CmdClearBanned(); return true; }
        if (std::strcmp(act, "OpenOutFullV2") == 0) { CmdOpenOut("FULL"); return true; }
        if (std::strcmp(act, "OpenOutBlockV1") == 0) { CmdOpenOut("BLOCK"); return true; }
        if (std::strcmp(act, "OpenOutManualV2") == 0) { CmdOpenOut("MANUAL"); return true; }
        if (std::strcmp(act, "SendV2Handshake") == 0) { CmdSendV2(); return true; }
        if (std::strcmp(act, "RemoteEofOut") == 0) { CmdRemoteEofOut(); return true; }
        if (std::strcmp(act, "OutHandshake") == 0) { CmdOutHandshake(); return true; }
        if (std::strcmp(act, "MisbehaveOut") == 0) { CmdMisbehaveOut(); return true; }
        if (std::strcmp(act, "CleanDiscOut") == 0) { CmdCleanDiscOut(); return true; }
        if (std::strcmp(act, "DisconnectNodes") == 0) { CmdDisconnectNodes(); return true; }
        if (std::strcmp(act, "PerformReconnections") == 0) { CmdPerformReconn(); return true; }
        return false;
    }
};

struct VarIdx {
    int inState, inPref, inOrder, in3TxRelay, banned, disc;
    int outState, outKind, reconnKind, outGrant, amTable, amAttempts;
    int lastDropSlot, lastEvictSlot, lastAmRefresh;
};

Harness* g_core = nullptr;
VarIdx g_v;
int g_nvars = 0;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void cleanup_core()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

void ensure_core()
{
    if (g_core && tlac_common::global_tmp().owner_pid == ::getpid()) return;
    tlac_common::global_tmp().ensure("netevict_tlac");
    if (!g_core) g_core = new Harness();
}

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
    cleanup_core();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);

    tlac_common::init_model();
    g_nvars = tlac_fuzz_nvars();
    g_v.inState = tlac_common::var_index("inState");
    g_v.inPref = tlac_common::var_index("inPref");
    g_v.inOrder = tlac_common::var_index("inOrder");
    g_v.in3TxRelay = tlac_common::var_index("in3TxRelay");
    g_v.banned = tlac_common::var_index("banned");
    g_v.disc = tlac_common::var_index("disc");
    g_v.outState = tlac_common::var_index("outState");
    g_v.outKind = tlac_common::var_index("outKind");
    g_v.reconnKind = tlac_common::var_index("reconnKind");
    g_v.outGrant = tlac_common::var_index("outGrant");
    g_v.amTable = tlac_common::var_index("amTable");
    g_v.amAttempts = tlac_common::var_index("amAttempts");
    g_v.lastDropSlot = tlac_common::var_index("lastDropSlot");
    g_v.lastEvictSlot = tlac_common::var_index("lastEvictSlot");
    g_v.lastAmRefresh = tlac_common::var_index("lastAmRefresh");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    for (int s = 1; s <= 4; ++s) {
        std::string mst = tlac_common::fcn_str_at(vs[g_v.inState], s);
        bool mpr = tlac_common::fcn_bool_at(vs[g_v.inPref], s);
        bool md = tlac_common::fcn_bool_at(vs[g_v.disc], s);
        if (mst != c.in_st[s] || mpr != c.in_pr[s] || md != c.disc[s]) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "netevict step %zu (%s): slot %d mismatch model=(st=%s pr=%d disc=%d) core=(st=%s pr=%d disc=%d)",
                step, act, s, mst.c_str(), (int)mpr, (int)md, c.in_st[s].c_str(), (int)c.in_pr[s], (int)c.disc[s]);
        }
    }
    for (int i = 1; i <= 3; ++i) {
        bool mb = tlac_common::fcn_bool_at(vs[g_v.banned], i);
        if (mb != c.banned[i]) {
            return tlac_common::mismatch(abort_on_mismatch, "netevict step %zu (%s): banned[%d] mismatch model=%d core=%d",
                                         step, act, i, (int)mb, (int)c.banned[i]);
        }
    }

    size_t ord_len = tlac_v_len(vs[g_v.inOrder]);
    std::vector<int> m_ord;
    m_ord.reserve(ord_len);
    for (size_t i = 1; i <= ord_len; ++i) {
        m_ord.push_back(static_cast<int>(tlac_common::fcn_int_at(vs[g_v.inOrder], static_cast<int64_t>(i))));
    }
    if (m_ord != c.in_ord) {
        return tlac_common::mismatch(abort_on_mismatch, "netevict step %zu (%s): inOrder mismatch model_len=%zu core_len=%zu",
                                     step, act, m_ord.size(), c.in_ord.size());
    }

    bool m_in3tx = tlac_common::as_bool(vs[g_v.in3TxRelay]);
    std::string m_ost = tlac_common::as_str(vs[g_v.outState]);
    std::string m_okd = tlac_common::as_str(vs[g_v.outKind]);
    std::string m_rkd = tlac_common::as_str(vs[g_v.reconnKind]);
    std::string m_ogr = tlac_common::as_str(vs[g_v.outGrant]);
    std::string m_amt = tlac_common::as_str(vs[g_v.amTable]);
    int m_ama = tlac_common::as_i32(vs[g_v.amAttempts]);
    int m_ldr = tlac_common::as_i32(vs[g_v.lastDropSlot]);
    int m_lev = tlac_common::as_i32(vs[g_v.lastEvictSlot]);
    bool m_lam = tlac_common::as_bool(vs[g_v.lastAmRefresh]);

    if (m_in3tx != c.in3_tx || m_ost != c.out_st || m_okd != c.out_kd ||
        m_rkd != c.rec_kd || m_ogr != c.grant_s || m_amt != c.am_tab ||
        m_ama != c.am_att || m_ldr != c.last_drop || m_lev != c.last_evict ||
        m_lam != c.last_am_refresh) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "netevict step %zu (%s): state mismatch "
            "model=(tx3=%d out=%s/%s rec=%s gr=%s am=%s/%d drop=%d ev=%d ref=%d) "
            "core=(tx3=%d out=%s/%s rec=%s gr=%s am=%s/%d drop=%d ev=%d ref=%d)",
            step, act,
            (int)m_in3tx, m_ost.c_str(), m_okd.c_str(), m_rkd.c_str(), m_ogr.c_str(),
            m_amt.c_str(), m_ama, m_ldr, m_lev, (int)m_lam,
            (int)c.in3_tx, c.out_st.c_str(), c.out_kd.c_str(), c.rec_kd.c_str(), c.grant_s.c_str(),
            c.am_tab.c_str(), c.am_att, c.last_drop, c.last_evict, (int)c.last_am_refresh);
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            ensure_core();
            g_core->Reset();
            return check_refinement(g_core->Observe(), 0, "Init", false);
        },
        [](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return check_refinement(g_core->Observe(), step_idx, act, false);
        },
        cleanup_core);
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    ensure_core();
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->Reset();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) tlac_common::mismatch(true, "unknown action: %s", act);
            check_refinement(g_core->Observe(), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_input)
