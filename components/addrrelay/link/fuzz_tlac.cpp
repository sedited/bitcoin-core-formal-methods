#include "../../../tools/fuzz_tlac_common.h"
#include "cfg_topo.h"

#include <addrman.h>
#include <chainparams.h>
#include <net.h>
#include <net_processing.h>
#include <netaddress.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <random.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <optional>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"addrrelay_fuzz_tlac"};
};

extern "C" bool __real__ZN7AddrMan3AddERKSt6vectorI8CAddressSaIS1_EERK8CNetAddrNSt6chrono8durationIlSt5ratioILl1ELl1EEEE(
    AddrMan*, const std::vector<CAddress>&, const CNetAddr&, std::chrono::seconds);

namespace {
bool g_capture_add = false;
std::vector<CAddress> g_added;
}

extern "C" bool __wrap__ZN7AddrMan3AddERKSt6vectorI8CAddressSaIS1_EERK8CNetAddrNSt6chrono8durationIlSt5ratioILl1ELl1EEEE(
    AddrMan* self, const std::vector<CAddress>& v, const CNetAddr& src, std::chrono::seconds penalty)
{
    if (g_capture_add) g_added.insert(g_added.end(), v.begin(), v.end());
    return __real__ZN7AddrMan3AddERKSt6vectorI8CAddressSaIS1_EERK8CNetAddrNSt6chrono8durationIlSt5ratioILl1ELl1EEEE(self, v, src, penalty);
}

namespace {

using namespace tlac_common;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 48;

struct CapturedMsg {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};

struct WireMsg {
    std::string type;
    std::vector<std::string> as;
    bool v2 = false;
};

struct EndSnap {
    bool disc = false;
    bool relay = false;
    int tok = 1;
    int nresp = 0;
    std::vector<std::string> resp;
    std::vector<std::string> pick;
    std::vector<std::string> kept;
};

struct ModelSnap {
    std::map<std::pair<std::string, std::string>, std::vector<WireMsg>> chan;
    std::map<std::pair<std::string, std::string>, EndSnap> st;
    std::map<std::string, std::set<std::string>> addrman;
    std::map<std::string, bool> ibd;
};

struct PeerInfo {
    CNode* node{nullptr};
    bool v1{false};
    bool flushed{false};
    bool remote_closed{false};
    bool synced_tip{false};
    std::chrono::seconds flush_time{0};
};

struct VarIdx {
    int chan = -1;
    int st = -1;
    int addrman = -1;
    int ibd = -1;
};

std::unique_ptr<TestChain100Setup> g_setup;
std::vector<CapturedMsg> g_sent;
NodeSeconds g_t0{};
CBlockHeader g_tip_hdr{};
std::map<std::string, CService> g_addrs;
std::map<std::vector<unsigned char>, std::string> g_names;
std::set<std::string> g_stale;
std::set<std::string> g_v1_nodes;
std::set<std::string> g_honest_nodes;
std::map<std::string, std::string> g_self;
std::map<std::string, std::string> g_from;
std::map<std::string, std::string> g_to;
std::map<std::string, std::string> g_type;
std::vector<std::string> g_sim_nodes;
VarIdx g_v;
NodeId g_next_id = 0;
bool g_model_initialized = false;
bool g_core_initialized = false;

void cleanup_worker_tmp()
{
    g_setup.reset();
    cleanup_pid_tmp();
}

void ensure_worker_tmp()
{
    static bool registered = false;
    init_pid_tmp("addrrelay_tlac");
    if (!registered) {
        registered = true;
        std::atexit(cleanup_worker_tmp);
    }
}

CService make_v1(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
    in_addr ip{};
    ip.s_addr = (uint32_t(d) << 24) | (uint32_t(c) << 16) | (uint32_t(b) << 8) | uint32_t(a);
    return CService{CNetAddr{ip}, 8333};
}

CService make_v2(const std::string& onion)
{
    CNetAddr na;
    if (!na.SetSpecial(onion)) std::abort();
    return CService{na, 8333};
}

ConnectionType parse_conn_type(bool out, const std::string& t)
{
    if (!out) return ConnectionType::INBOUND;
    if (t == "block") return ConnectionType::BLOCK_RELAY;
    if (t == "feeler") return ConnectionType::FEELER;
    if (t == "addrfetch") return ConnectionType::ADDR_FETCH;
    return ConnectionType::OUTBOUND_FULL_RELAY;
}

std::string ep_owner(const std::string& cn, const std::string& dir)
{
    return (dir == "o") ? g_from.at(cn) : g_to.at(cn);
}

std::pair<std::string, std::string> ep_other(const std::string& cn, const std::string& dir)
{
    return {cn, (dir == "o") ? "i" : "o"};
}

std::string addr_name(const CService& a)
{
    auto it = g_names.find(a.GetKey());
    return it == g_names.end() ? "?" : it->second;
}

std::string fmt_wire_msg(const std::string& cn, const WireMsg& m)
{
    if (m.type == "version" || m.type == "sendaddrv2" || m.type == "verack" || m.type == "getaddr") {
        return cn + ":" + m.type;
    }
    std::vector<std::string> sorted = m.as;
    std::sort(sorted.begin(), sorted.end());
    std::string joined;
    for (size_t i = 0; i < sorted.size(); ++i) {
        if (i) joined += ",";
        joined += sorted[i];
    }
    return cn + ":addr:" + (m.v2 ? "v2:" : "v1:") + joined;
}

struct NodeSim {
    std::string node_name;
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::map<std::string, PeerInfo> peers;
    std::optional<CService> local_svc;
    std::chrono::seconds cur_time{0};
    std::vector<std::pair<std::string, std::string>> outs;

    void Clear()
    {
        if (connman && peerman) {
            for (CNode* n : connman->TestNodes()) peerman->FinalizeNode(*n);
            connman->ClearTestNodes();
        }
        peers.clear();
        peerman.reset();
        connman.reset();
        addrman.reset();
        local_svc.reset();
        outs.clear();
    }

    ~NodeSim()
    {
        Clear();
    }

    void Reset(const std::string& name)
    {
        Clear();
        node_name = name;
        cur_time = g_t0.time_since_epoch();
        SetMockTime(cur_time);

        std::string sn = g_self.at(name);
        if (sn != "none") {
            local_svc = g_addrs.at(sn);
        }

        addrman = std::make_unique<AddrMan>(*g_setup->m_node.netgroupman, true, 0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *addrman, *g_setup->m_node.netgroupman, Params());
        connman->SetPeerConnectTimeout(std::chrono::hours{24 * 365});
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, *g_setup->m_node.chainman, *g_setup->m_node.mempool, *g_setup->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        std::vector<CAddress> seed;
        for (size_t i = 0; i < TOPO_SEED_COUNT; ++i) {
            if (name == TOPO_SEED[i].node) {
                seed.emplace_back(g_addrs.at(TOPO_SEED[i].addr), SERVICES, std::chrono::time_point_cast<std::chrono::seconds>(NodeClock::now()));
            }
        }
        if (!seed.empty() && !addrman->Add(seed, make_v1(45, 45, 45, 45), std::chrono::seconds{0})) std::abort();

        static const char* PEER_ONIONS[] = {
            "kt44inocv5u26wus6jzpwicuhgt2k4jtnmnk2p5dqxilzdjswrubfoid.onion",
            "amflocvrc2uboaqdufcww35rvsbu6tqy4pxy2xdhwqdi2lx2e3xmvtid.onion",
            "7pzegnkrehsuoomvgiaoprwxkpkokqili6cqojuv5vxio7xrfdcstnad.onion",
        };
        uint8_t pidx = 1;
        for (const auto& [cn, fr] : g_from) {
            for (const char* d : {"o", "i"}) {
                if (ep_owner(cn, d) != name) continue;
                bool out = (std::strcmp(d, "o") == 0);
                std::string oth_owner = ep_owner(cn, out ? "i" : "o");
                bool v1 = g_v1_nodes.contains(oth_owner);
                CService psvc = (local_svc && !local_svc->IsAddrV1Compatible() && !v1)
                                    ? make_v2(PEER_ONIONS[(pidx - 1) % 3])
                                    : make_v1(100, pidx, 1, 1);
                ++pidx;
                CAddress paddr{psvc, SERVICES};
                CNode* n = new CNode{++g_next_id, nullptr, paddr, 0, 0, CAddress{}, "", parse_conn_type(out, g_type.at(cn)), false, 0};
                peerman->InitializeNode(*n, SERVICES);
                connman->AddTestNode(*n);
                peers[cn] = {n, v1, false, false, false, cur_time};
                if (out) {
                    LOCK(NetEventsInterface::g_msgproc_mutex);
                    peerman->SendMessages(*n);
                }
            }
        }
        g_sent.clear();
        for (auto& [_, p] : peers) connman->FlushSendBuffer(*p.node);
        outs.clear();
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(m));
    }

    void Drain(CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16; ++i) {
            n.fPauseSend = false;
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    void Collect()
    {
        for (auto& m : g_sent) {
            std::string to;
            CNode* target = nullptr;
            for (const auto& [cn, p] : peers) {
                if (p.node->addr == m.addr) {
                    to = cn;
                    target = p.node;
                }
            }
            if (!target) continue;
            if (m.type == NetMsgType::VERSION || m.type == NetMsgType::SENDADDRV2 ||
                m.type == NetMsgType::VERACK || m.type == NetMsgType::GETADDR) {
                outs.emplace_back(to, to + ":" + m.type);
            } else if (m.type == NetMsgType::ADDR || m.type == NetMsgType::ADDRV2) {
                DataStream s{m.data};
                std::vector<CAddress> v;
                if (m.type == NetMsgType::ADDRV2) {
                    s >> CAddress::V2_NETWORK(v);
                } else {
                    s >> CAddress::V1_NETWORK(v);
                }
                std::vector<std::string> anames;
                for (const auto& a : v) anames.push_back(addr_name(a));
                std::sort(anames.begin(), anames.end());
                std::string joined;
                for (size_t i = 0; i < anames.size(); ++i) {
                    if (i) joined += ",";
                    joined += anames[i];
                }
                std::string fmt = (m.type == NetMsgType::ADDRV2) ? "v2" : "v1";
                outs.emplace_back(to, to + ":addr:" + fmt + ":" + joined);
            }
        }
        g_sent.clear();
        for (auto& [_, p] : peers) connman->FlushSendBuffer(*p.node);
    }

    void Recv(const std::string& cn, const WireMsg& m, const std::vector<std::string>& getaddr_want,
              const std::vector<std::string>& addr_order)
    {
        SetMockTime(cur_time);
        PeerInfo& pi = peers.at(cn);
        CNode& n = *pi.node;
        if (m.type == "version") {
            int32_t ver = pi.v1 ? 70015 : PROTOCOL_VERSION;
            Deliver(n, NetMsg::Make(NetMsgType::VERSION, ver, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                    int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                    uint64_t{g_setup->m_rng.rand64() | 1}, std::string{}, int32_t{100}, true));
            Drain(n);
        } else if (m.type == "verack") {
            Deliver(n, NetMsg::Make(NetMsgType::VERACK));
            Drain(n);
            if (!pi.synced_tip && n.fSuccessfullyConnected && !n.fDisconnect && n.IsOutboundOrBlockRelayConn()) {
                pi.synced_tip = true;
                std::vector<CBlock> hdrs;
                hdrs.emplace_back(g_tip_hdr);
                Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
                Drain(n);
            }
        } else if (m.type == "sendaddrv2") {
            Deliver(n, NetMsg::Make(NetMsgType::SENDADDRV2));
            Drain(n);
        } else if (m.type == "getaddr") {
            std::set<std::string> want(getaddr_want.begin(), getaddr_want.end());
            AddrMan resp_am(*g_setup->m_node.netgroupman, true, 0);
            if (!want.empty()) {
                std::vector<CAddress> good;
                for (const auto& a : addrman->GetAddr(1000, 100, std::nullopt)) {
                    auto it = g_names.find(a.GetKey());
                    if (it != g_names.end() && want.contains(it->second)) {
                        good.push_back(a);
                    }
                }
                CNetAddr dummy_src = make_v1(44, 44, 44, 44);
                resp_am.Add(good, dummy_src, std::chrono::seconds{0});
                size_t target = good.size() * 5;
                for (uint16_t j = 1; resp_am.Size() < target && j < 1000; ++j) {
                    CAddress pad{make_v1(50 + (j / 200), 1 + (j % 200), 77, 88), SERVICES, NodeSeconds{std::chrono::seconds{1}}};
                    resp_am.Add({pad}, dummy_src, std::chrono::seconds{0});
                }
            }
            connman->SetAddrman(resp_am);
            connman->ResetAddrCache();
            Deliver(n, NetMsg::Make(NetMsgType::GETADDR));
            Drain(n);
            connman->SetAddrman(*addrman);
            connman->ResetAddrCache();
        } else if (m.type == "addr") {
            std::vector<CAddress> v;
            auto now = NodeClock::now();
            for (const auto& aname : addr_order) {
                bool stale = g_stale.contains(aname);
                auto ts = std::chrono::time_point_cast<std::chrono::seconds>(stale ? (now - std::chrono::hours{1}) : now);
                v.emplace_back(g_addrs.at(aname), SERVICES, ts);
            }
            if (m.v2) {
                Deliver(n, NetMsg::Make(NetMsgType::ADDRV2, CAddress::V2_NETWORK(v)));
            } else {
                Deliver(n, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(v)));
            }
            Drain(n);
        }
    }

    void Flush(const std::string& cn)
    {
        PeerInfo& pi = peers.at(cn);
        if (pi.flushed) {
            pi.flush_time = std::max(pi.flush_time, cur_time) + std::chrono::seconds{600};
            SetMockTime(pi.flush_time);
        } else {
            pi.flush_time = cur_time;
            SetMockTime(cur_time);
        }
        pi.flushed = true;
        fListen = false;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*pi.node);
        }
        SetMockTime(cur_time);
    }

    void Announce(const std::string& cn)
    {
        PeerInfo& pi = peers.at(cn);
        SetMockTime(cur_time);
        pi.flushed = true;
        pi.flush_time = cur_time;
        if (local_svc) {
            fListen = true;
            AddLocal(*local_svc, LOCAL_MANUAL, true);
        } else {
            fListen = false;
        }
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*pi.node);
        }
        if (local_svc) {
            RemoveLocal(*local_svc);
            fListen = false;
        }
    }

    void Refill()
    {
        cur_time += std::chrono::seconds{10};
        SetMockTime(cur_time);
    }

    std::set<std::string> ObserveAddrman() const
    {
        std::set<std::string> am;
        for (const auto& a : addrman->GetAddr(1000, 100, std::nullopt)) {
            auto it = g_names.find(a.GetKey());
            if (it != g_names.end()) am.insert(it->second);
        }
        return am;
    }
};

std::vector<std::string> sorted_str_vec(tlac_v s)
{
    auto out = to_str_vec(s);
    std::sort(out.begin(), out.end());
    return out;
}

WireMsg decode_msg(tlac_v mv)
{
    WireMsg m;
    m.type = rec_str(mv, "t");
    m.as = sorted_str_vec(rec_get(mv, "as"));
    m.v2 = rec_bool(mv, "v2");
    return m;
}

std::pair<std::string, std::string> decode_ep_key(tlac_v k)
{
    return {fcn_str_at(k, 1), fcn_str_at(k, 2)};
}

ModelSnap read_model_snap()
{
    std::array<tlac_v, 16> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    ModelSnap snap;

    tlac_v ch_fn = vs[g_v.chan];
    for (size_t i = 0, ch_n = tlac_v_len(ch_fn); i < ch_n; ++i) {
        auto ep = decode_ep_key(tlac_v_fcn_key(ch_fn, i));
        tlac_v seq = tlac_v_fcn_val(ch_fn, i);
        size_t slen = tlac_v_len(seq);
        std::vector<WireMsg> msgs;
        msgs.reserve(slen);
        for (size_t j = 1; j <= slen; ++j) {
            msgs.push_back(decode_msg(fcn_get_int(seq, static_cast<int64_t>(j))));
        }
        snap.chan[ep] = std::move(msgs);
    }

    tlac_v st_fn = vs[g_v.st];
    for (size_t i = 0, st_n = tlac_v_len(st_fn); i < st_n; ++i) {
        auto ep = decode_ep_key(tlac_v_fcn_key(st_fn, i));
        tlac_v r = tlac_v_fcn_val(st_fn, i);
        EndSnap es;
        es.disc = rec_bool(r, "disc");
        es.relay = rec_bool(r, "relay");
        es.tok = static_cast<int>(rec_int(r, "tok"));
        es.nresp = static_cast<int>(rec_int(r, "nresp"));
        es.resp = sorted_str_vec(rec_get(r, "resp"));
        es.pick = sorted_str_vec(rec_get(r, "pick"));
        es.kept = sorted_str_vec(rec_get(r, "kept"));
        snap.st[ep] = std::move(es);
    }

    snap.addrman = to_str_strset_map(vs[g_v.addrman]);
    snap.ibd = to_str_bool_map(vs[g_v.ibd]);
    return snap;
}

void init_model_once()
{
    if (g_model_initialized) return;
    g_model_initialized = true;
    for (size_t i = 0; i < TOPO_NODE_COUNT; ++i) {
        const auto& nd = TOPO_NODES[i];
        g_self[nd.name] = nd.self_addr;
        if (nd.v1) g_v1_nodes.insert(nd.name);
        if (nd.honest) g_honest_nodes.insert(nd.name);
        if (nd.honest && !nd.v1) g_sim_nodes.emplace_back(nd.name);
    }
    for (size_t i = 0; i < TOPO_CONN_COUNT; ++i) {
        const auto& c = TOPO_CONNS[i];
        g_from[c.name] = c.from;
        g_to[c.name] = c.to;
        g_type[c.name] = c.ctype;
    }

    init_model();
    g_v.chan = var_index("chan");
    g_v.st = var_index("st");
    g_v.addrman = var_index("addrman");
    g_v.ibd = var_index("ibd");
}

void ensure_core_once()
{
    if (g_core_initialized) return;
    g_core_initialized = true;
    ensure_worker_tmp();

    g_setup = std::make_unique<TestChain100Setup>();
    g_reachable_nets.Add(NET_ONION);
    if (g_setup->m_node.chainman->IsInitialBlockDownload()) {
        static_cast<TestChainstateManager&>(*g_setup->m_node.chainman).JumpOutOfIbd();
    }
    g_t0 = NodeSeconds{std::chrono::seconds{GetTime()}};
    g_tip_hdr = WITH_LOCK(cs_main, return g_setup->m_node.chainman->ActiveChain().Tip()->GetBlockHeader());
    CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
        if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
    };

    static const char* ONIONS[] = {
        "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion",
        "vww6ybal4bd7szmgncyruucpgfkqahzddi37ktceo3ah7ngmcopnpyyd.onion",
        "2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion",
    };
    uint8_t v1_idx = 0, v2_idx = 0;
    for (size_t i = 0; i < TOPO_ADDR_COUNT; ++i) {
        const auto& a = TOPO_ADDRS[i];
        CService svc = a.v2only ? make_v2(ONIONS[(v2_idx++) % 3]) : make_v1(1 + v1_idx, 2 + v1_idx, 3 + v1_idx, 4 + v1_idx);
        if (!a.v2only) ++v1_idx;
        g_addrs[a.name] = svc;
        g_names[svc.GetKey()] = a.name;
        if (a.stale) g_stale.insert(a.name);
    }
}

struct HistStep {
    std::string act;
    ModelSnap cur;
};

struct World {
    std::map<std::string, NodeSim> sims;
    ModelSnap prev;
    ModelSnap init;
    std::vector<HistStep> hist;
    std::map<size_t, std::vector<std::string>> orders;
    bool replaying{false};

    void Reset()
    {
        ensure_core_once();
        for (const auto& nm : g_sim_nodes) {
            sims[nm].Reset(nm);
        }
        prev = read_model_snap();
        init = prev;
        hist.clear();
        orders.clear();
    }
};

enum class CheckRes { OK, MISMATCH };

CheckRes check_node(NodeSim& sim, const ModelSnap& prev, const ModelSnap& cur,
                    size_t step, const char* act, bool abort_on_mismatch)
{
    sim.Collect();
    const std::string& x = sim.node_name;

    std::set<std::string> c_am = sim.ObserveAddrman();
    const auto& m_am = cur.addrman.at(x);

    std::set<std::string> c_disc, m_disc;
    std::set<std::string> c_relay, m_relay;
    std::vector<std::pair<std::string, std::string>> m_outs;

    for (const auto& [cn, pi] : sim.peers) {
        std::string dir = (g_from.at(cn) == x) ? "o" : "i";
        std::pair<std::string, std::string> ep{cn, dir};
        if (!pi.remote_closed) {
            if (pi.node->fDisconnect) c_disc.insert(cn);
            if (cur.st.at(ep).disc) m_disc.insert(cn);
        }
        CNodeStateStats stats;
        if (sim.peerman->GetNodeStateStats(pi.node->GetId(), stats) && stats.m_addr_relay_enabled) {
            c_relay.insert(cn);
        }
        if (cur.st.at(ep).relay) m_relay.insert(cn);

        auto oep = ep_other(cn, dir);
        const auto& old_ch = prev.chan.at(oep);
        const auto& new_ch = cur.chan.at(oep);
        if (new_ch.size() > old_ch.size()) {
            for (size_t i = old_ch.size(); i < new_ch.size(); ++i) {
                m_outs.emplace_back(cn, fmt_wire_msg(cn, new_ch[i]));
            }
        }
    }

    std::stable_sort(sim.outs.begin(), sim.outs.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    std::stable_sort(m_outs.begin(), m_outs.end(), [](const auto& a, const auto& b) { return a.first < b.first; });

    std::vector<std::string> c_out_s, m_out_s;
    for (const auto& [_, msg] : sim.outs) c_out_s.push_back(msg);
    for (const auto& [_, msg] : m_outs) m_out_s.push_back(msg);
    sim.outs.clear();

    bool c_ibd = g_setup->m_node.chainman->IsInitialBlockDownload();
    bool m_ibd = cur.ibd.at(x);

    bool other_ok = (c_disc == m_disc && c_relay == m_relay && c_ibd == m_ibd && c_out_s == m_out_s);
    if (c_am != m_am) {
        mismatch(abort_on_mismatch, "step %zu (%s) node %s: addrman mismatch model_sz=%zu core_sz=%zu",
                 step, act, x.c_str(), m_am.size(), c_am.size());
        return CheckRes::MISMATCH;
    }

    if (!other_ok) {
        mismatch(abort_on_mismatch, "step %zu (%s) node %s: state mismatch disc(%zu/%zu) relay(%zu/%zu) ibd(%d/%d) outs(%zu/%zu)",
                 step, act, x.c_str(), m_disc.size(), c_disc.size(), m_relay.size(), c_relay.size(),
                 (int)m_ibd, (int)c_ibd, m_out_s.size(), c_out_s.size());
        return CheckRes::MISMATCH;
    }
    return CheckRes::OK;
}

bool parse_ep_act(const char* act, std::string& op, std::string& cn, std::string& dir)
{
    const char* p1 = std::strchr(act, '_');
    if (!p1) return false;
    op.assign(act, p1 - act);
    if (op == "LeaveIBD") {
        cn = p1 + 1;
        dir.clear();
        return true;
    }
    const char* p2 = std::strrchr(p1 + 1, '_');
    if (!p2 || p2 == p1 + 1) return false;
    cn.assign(p1 + 1, p2 - (p1 + 1));
    dir = p2 + 1;
    return true;
}

bool init_checks(World& w, bool abort_on_mismatch)
{
    for (auto& [_, sim] : w.sims) {
        if (check_node(sim, w.prev, w.prev, 0, "Init", abort_on_mismatch) != CheckRes::OK) return false;
    }
    return true;
}

CheckRes step_world(World& w, const char* act, ModelSnap cur, bool abort_on_mismatch);

bool replay_world(World& w)
{
    std::vector<HistStep> hist = std::move(w.hist);
    w.hist.clear();
    for (const auto& nm : g_sim_nodes) w.sims[nm].Reset(nm);
    w.prev = w.init;
    w.replaying = true;
    bool ok = init_checks(w, false);
    for (size_t i = 0; ok && i < hist.size(); ++i) {
        ok = step_world(w, hist[i].act.c_str(), hist[i].cur, false) == CheckRes::OK;
    }
    w.replaying = false;
    return ok;
}

void mark_remote_closed(World& w, const std::string& cn, const std::string& dir, const ModelSnap& cur)
{
    std::pair<std::string, std::string> ep{cn, dir};
    if (!w.prev.st.at(ep).disc && cur.st.at(ep).disc) {
        std::string peer_owner = ep_owner(cn, (dir == "o") ? "i" : "o");
        auto pit = w.sims.find(peer_owner);
        if (pit != w.sims.end()) pit->second.peers.at(cn).remote_closed = true;
    }
}

CheckRes step_world(World& w, const char* act, ModelSnap cur, bool abort_on_mismatch)
{
    size_t step_idx = w.hist.size() + 1;
    std::string op, cn, dir;
    if (!parse_ep_act(act, op, cn, dir)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        if (abort_on_mismatch) std::abort();
        return CheckRes::MISMATCH;
    }

    if (op == "AdvSend" || op == "AdvRecv" || op == "LeaveIBD") {
        w.hist.push_back({act, cur});
        w.prev = std::move(cur);
        return CheckRes::OK;
    }

    std::string owner = ep_owner(cn, dir);
    std::pair<std::string, std::string> ep{cn, dir};
    auto sim_it = w.sims.find(owner);
    if (sim_it == w.sims.end()) {
        mark_remote_closed(w, cn, dir, cur);
        w.hist.push_back({act, cur});
        w.prev = std::move(cur);
        return CheckRes::OK;
    }

    NodeSim& sim = sim_it->second;

    if (op == "Recv") {
        const auto& q = w.prev.chan.at(ep);
        if (q.empty()) {
            std::fprintf(stderr, "step %zu (%s): empty prev chan\n", step_idx, act);
            if (abort_on_mismatch) std::abort();
            return CheckRes::MISMATCH;
        }
        const WireMsg m = q.front();
        std::vector<std::string> want;
        if (m.type == "getaddr" && cur.st.at(ep).nresp > w.prev.st.at(ep).nresp) {
            want = cur.st.at(ep).pick;
        }
        auto oit = w.orders.find(step_idx);
        const bool probe = (oit == w.orders.end());
        std::vector<std::string> order = probe ? m.as : oit->second;
        g_added.clear();
        g_capture_add = (m.type == "addr");
        sim.Recv(cn, m, want, order);
        g_capture_add = false;
        if (m.type == "addr" && probe && !w.replaying) {
            std::set<std::string> got;
            for (const auto& a : g_added) got.insert(addr_name(a));
            const auto& kept = cur.st.at(ep).kept;
            std::set<std::string> want_kept(kept.begin(), kept.end());
            if (got != want_kept) {
                std::vector<size_t> pos;
                for (size_t i = 0; i < order.size(); ++i) {
                    if (got.contains(order[i])) pos.push_back(i);
                }
                if (pos.size() == kept.size() && kept.size() < order.size()) {
                    std::vector<std::string> rest;
                    for (const auto& a : order) {
                        if (!want_kept.contains(a)) rest.push_back(a);
                    }
                    std::vector<std::string> placed(order.size());
                    std::vector<bool> used(order.size(), false);
                    for (size_t i = 0; i < pos.size(); ++i) {
                        placed[pos[i]] = kept[i];
                        used[pos[i]] = true;
                    }
                    size_t r = 0;
                    for (size_t i = 0; i < order.size(); ++i) {
                        if (!used[i]) placed[i] = rest[r++];
                    }
                    w.orders[step_idx] = std::move(placed);
                    if (!replay_world(w)) {
                        mismatch(abort_on_mismatch, "step %zu (%s): replay diverged", step_idx, act);
                        return CheckRes::MISMATCH;
                    }
                    return step_world(w, act, std::move(cur), abort_on_mismatch);
                }
            }
        }
        mark_remote_closed(w, cn, dir, cur);
    } else if (op == "Announce") {
        sim.Announce(cn);
    } else if (op == "Flush") {
        sim.Flush(cn);
    } else if (op == "Refill") {
        sim.Refill();
    } else {
        std::fprintf(stderr, "unknown op: %s\n", op.c_str());
        if (abort_on_mismatch) std::abort();
        return CheckRes::MISMATCH;
    }

    CheckRes res = check_node(sim, w.prev, cur, step_idx, act, abort_on_mismatch);
    w.hist.push_back({act, cur});
    w.prev = std::move(cur);
    return res;
}

struct BfsCtx : BfsStats {
    World world;
};

int bfs_reset_cb(void* ud, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->world.Reset();
    return c->record_check(init_checks(c->world, false));
}

int bfs_step_cb(void* ud, const char* act, size_t step_idx, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    c->compared++;
    (void)step_idx;
    CheckRes r = step_world(c->world, act, read_model_snap(), false);
    if (r == CheckRes::MISMATCH) return c->on_mismatch();
    return TLAC_BFS_CB_OK;
}

size_t bfs_save_cb(void* ud, void** buf)
{
    auto* c = static_cast<BfsCtx*>(ud);
    for (auto& [_, sim] : c->world.sims) sim.Clear();
    cleanup_worker_tmp();
    return c->save(buf);
}

int run_bfs_mode()
{
    BfsCtx ctx{};
    return run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, bfs_save_cb);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();

    World w;
    w.Reset();
    init_checks(w, true);

    size_t steps = size < MAX_STEPS ? size : MAX_STEPS;
    for (size_t step = 0; step < steps; ++step) {
        if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
        size_t n_succ = tlac_fuzz_next_count();
        if (n_succ == 0) break;

        size_t pick = data[step] % n_succ;
        std::string act = tlac_fuzz_succ_act_name(pick);
        if (tlac_fuzz_select_next(pick) != TLAC_OK) std::abort();
        if (step_world(w, act.c_str(), read_model_snap(), true) != CheckRes::OK) std::abort();
    }
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_one)
