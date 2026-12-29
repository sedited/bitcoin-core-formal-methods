#include "../../../tools/fuzz_tlac_common.h"
#include "pr_cfg.h"

#include <addresstype.h>
#include <addrman.h>
#include <chainparams.h>
#include <compat/compat.h>
#include <consensus/amount.h>
#include <netaddress.h>
#include <netbase.h>
#include <node/protocol_version.h>
#include <primitives/transaction.h>
#include <protocol.h>
#include <scheduler.h>
#include <script/script.h>
#include <script/sign.h>
#include <streams.h>
#include <sync.h>
#include <txmempool.h>
#include <util/fs.h>
#include <util/sock.h>
#include <util/strencodings.h>
#include <util/threadinterrupt.h>
#include <util/time.h>

#define private public
#define protected public
#include <i2p.h>
#include <net.h>
#include <private_broadcast.h>
#undef protected
#undef private

#include <net_processing.h>
#include <netmessagemaker.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <validation.h>
#include "fuzz_tlac_np.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <cerrno>
#include <cstring>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"privrelay_fuzz_tlac"};
};

extern void ResetNetbaseProxiesForHarness();

namespace {

using namespace tlac_common;

constexpr uint16_t TOR_PORT = 9050;
constexpr uint16_t SAM_PORT = 7656;
constexpr size_t MAX_STEPS = 48;
int64_t g_base_time = 1700000000;

struct SockSpy {
    bool used_sam{false};
    bool used_tor{false};
    bool used_direct{false};
    std::string last_sam_connect_id;
};

SockSpy g_spy;
std::string g_sam_connect_res{"OK"};
uint32_t g_i2p_dest_seq{1};

std::string MakeValidI2PB64(uint32_t seq)
{
    std::vector<uint8_t> raw(387, static_cast<uint8_t>((seq * 37u + 11u) & 0xffu));
    raw[0] = static_cast<uint8_t>(seq & 0xffu);
    raw[1] = static_cast<uint8_t>((seq >> 8) & 0xffu);
    raw[385] = 0;
    raw[386] = 0;
    std::string b64 = EncodeBase64(raw);
    for (char& c : b64) {
        if (c == '+') c = '-';
        else if (c == '/') c = '~';
    }
    return b64;
}

std::string g_peer_i2p_b64;

class DispatchSock final : public ZeroSock {
public:
    enum class Kind { NONE, SAM, TOR, DIRECT };

    int Connect(const sockaddr* addr, socklen_t addr_len) const override
    {
        CService dst;
        if (!dst.SetSockAddr(addr, addr_len)) {
            errno = EINVAL;
            return SOCKET_ERROR;
        }
        if (dst.IsLocal() && dst.GetPort() == SAM_PORT) {
            m_kind = Kind::SAM;
            g_spy.used_sam = true;
            return 0;
        }
        if (dst.IsLocal() && dst.GetPort() == TOR_PORT) {
            m_kind = Kind::TOR;
            g_spy.used_tor = true;
            return 0;
        }
        m_kind = Kind::DIRECT;
        g_spy.used_direct = true;
        return 0;
    }

    ssize_t Send(const void* data, size_t len, int) const override
    {
        if (m_kind == Kind::SAM) {
            const char* p = static_cast<const char*>(data);
            m_sent.append(p, len);
            size_t nl = 0;
            while ((nl = m_sent.find('\n')) != std::string::npos) {
                std::string line = m_sent.substr(0, nl);
                m_sent.erase(0, nl + 1);
                HandleSamLine(line);
            }
            return static_cast<ssize_t>(len);
        }
        if (m_kind == Kind::TOR) {
            const auto* p = static_cast<const uint8_t*>(data);
            if (m_socks_step == 0) {
                if (len >= 3 && p[0] == 0x05 && p[2] == 0x02) {
                    m_socks_auth = true;
                    m_reply.insert(m_reply.end(), {0x05, 0x02});
                } else {
                    m_socks_auth = false;
                    m_reply.insert(m_reply.end(), {0x05, 0x00});
                }
            } else if (m_socks_auth && m_socks_step == 1) {
                m_reply.insert(m_reply.end(), {0x01, 0x00});
            } else {
                m_reply.insert(m_reply.end(), {0x05, 0x00, 0x00, 0x01, 127, 0, 0, 1, 0x20, 0x8d});
            }
            ++m_socks_step;
            return static_cast<ssize_t>(len);
        }
        return static_cast<ssize_t>(len);
    }

    ssize_t Recv(void* buf, size_t len, int flags) const override
    {
        if (m_kind == Kind::SAM) {
            if (m_sam_recv.empty()) {
                errno = EAGAIN;
                return -1;
            }
            size_t n = std::min(len, m_sam_recv.size());
            std::memcpy(buf, m_sam_recv.data(), n);
            if ((flags & MSG_PEEK) == 0) m_sam_recv.erase(0, n);
            return static_cast<ssize_t>(n);
        }
        if (m_kind == Kind::TOR) {
            if (m_reply.empty()) {
                errno = EAGAIN;
                return -1;
            }
            size_t n = std::min(len, m_reply.size());
            std::memcpy(buf, m_reply.data(), n);
            if ((flags & MSG_PEEK) == 0) m_reply.erase(m_reply.begin(), m_reply.begin() + static_cast<std::ptrdiff_t>(n));
            return static_cast<ssize_t>(n);
        }
        return 0;
    }

    bool IsConnected(std::string&) const override
    {
        return true;
    }

private:
    void HandleSamLine(const std::string& line) const
    {
        if (line.starts_with("HELLO VERSION")) {
            m_sam_recv.append("HELLO REPLY RESULT=OK VERSION=3.1\n");
            return;
        }
        if (line.starts_with("DEST GENERATE")) {
            std::string b64 = MakeValidI2PB64(++g_i2p_dest_seq);
            m_sam_recv.append("DEST REPLY PUB=" + b64 + " PRIV=" + b64 + "\n");
            return;
        }
        if (line.starts_with("SESSION CREATE")) {
            std::string b64 = MakeValidI2PB64(++g_i2p_dest_seq);
            m_sam_recv.append("SESSION STATUS RESULT=OK DESTINATION=" + b64 + "\n");
            return;
        }
        if (line.starts_with("NAMING LOOKUP")) {
            m_sam_recv.append("NAMING REPLY RESULT=OK NAME=peer.b32.i2p VALUE=" + g_peer_i2p_b64 + "\n");
            return;
        }
        if (line.starts_with("STREAM CONNECT")) {
            auto pos = line.find("ID=");
            if (pos != std::string::npos) {
                pos += 3;
                auto end = line.find(' ', pos);
                g_spy.last_sam_connect_id = line.substr(pos, end == std::string::npos ? std::string::npos : end - pos);
            }
            m_sam_recv.append("STREAM STATUS RESULT=" + g_sam_connect_res + "\n");
            return;
        }
    }

    mutable Kind m_kind{Kind::NONE};
    mutable std::string m_sent;
    mutable std::string m_sam_recv;
    mutable int m_socks_step{0};
    mutable bool m_socks_auth{false};
    mutable std::vector<uint8_t> m_reply;
};

struct SentMsg {
    NodeId id{-1};
    std::string type;
    std::vector<unsigned char> data;
};

struct VarIdx {
    int hasTor{-1};
    int hasI2p{-1};
    int hasClearnet{-1};
    int hasPersistI2p{-1};
    int torOkOnce{-1};
    int unusedI2p{-1};
    int i2pTransKeySaved{-1};
    int pPhase{-1};
    int pType{-1};
    int pNet{-1};
    int pViaProxy{-1};
    int pHasTransI2p{-1};
    int pUsedPersistI2p{-1};
    int pSentInv{-1};
    int pSentTx{-1};
    int pConfirmed{-1};
    int pWantDisc{-1};
    int tracked{-1};
    int planned{-1};
    int picked{-1};
    int confirmed{-1};
    int resolved{-1};
    int numToOpen{-1};
    int mp{-1};
    int act{-1};
    int obs{-1};
};

struct PeerObs {
    std::string phase;
    std::string type;
    std::string net;
    bool via_proxy{false};
    bool has_trans_i2p{false};
    bool used_persist_i2p{false};
    std::string sent_inv;
    bool sent_tx{false};
    bool confirmed{false};
    bool want_disc{false};
};

struct ModelObs {
    bool has_tor{false};
    bool has_i2p{false};
    bool has_clearnet{false};
    bool has_persist_i2p{false};
    bool tor_ok_once{false};
    int unused_i2p{0};
    bool i2p_trans_key_saved{false};
    std::array<PeerObs, PR_NUM_PEERS> peers{};
    std::set<std::string> tracked;
    std::map<std::string, int> planned;
    std::map<std::string, int> picked;
    std::map<std::string, int> confirmed;
    std::map<std::string, bool> resolved;
    int num_to_open{0};
    std::set<std::string> mp;
    std::set<std::string> obs_elig_nets;
    bool obs_tor_proxy_clr{false};
    bool obs_have_pending{false};
    std::string obs_i2p_phase;
    std::string act_k;
    int act_p{0};
    std::string act_t;
    std::string act_net;
    std::array<bool, 4> act_prof{};
};

struct PeerSlot {
    CNode* node{nullptr};
    bool via_proxy{false};
    bool used_persist_i2p{false};
    bool sent_tx{false};
    uint64_t ping_nonce{0};
};

VarIdx g_v;
bool g_model_init = false;
bool g_core_init = false;
std::unique_ptr<TestChain100Setup> g_setup;
std::map<std::string, CTransactionRef> g_txs;
std::vector<SentMsg> g_sent;
fs::path g_persist_key_file;
Proxy g_tor_proxy;
Proxy g_sam_proxy;
std::array<CAddress, PR_NUM_PEERS> g_i2p_addrs;
std::array<CAddress, PR_NUM_PEERS> g_onion_addrs;
std::array<CAddress, PR_NUM_PEERS> g_ipv4_addrs;

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             CAmount out_val, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(out_val, out_spk);
    uint256 sighash = SignatureHash(parent->vout[out_idx].scriptPubKey, tx, 0, SIGHASH_ALL,
                                    parent->vout[out_idx].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

void cleanup_worker()
{
    g_txs.clear();
    g_setup.reset();
    cleanup_pid_tmp();
}

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    init_model();
    g_v.hasTor = var_index("hasTor");
    g_v.hasI2p = var_index("hasI2p");
    g_v.hasClearnet = var_index("hasClearnet");
    g_v.hasPersistI2p = var_index("hasPersistI2p");
    g_v.torOkOnce = var_index("torOkOnce");
    g_v.unusedI2p = var_index("unusedI2p");
    g_v.i2pTransKeySaved = var_index("i2pTransKeySaved");
    g_v.pPhase = var_index("pPhase");
    g_v.pType = var_index("pType");
    g_v.pNet = var_index("pNet");
    g_v.pViaProxy = var_index("pViaProxy");
    g_v.pHasTransI2p = var_index("pHasTransI2p");
    g_v.pUsedPersistI2p = var_index("pUsedPersistI2p");
    g_v.pSentInv = var_index("pSentInv");
    g_v.pSentTx = var_index("pSentTx");
    g_v.pConfirmed = var_index("pConfirmed");
    g_v.pWantDisc = var_index("pWantDisc");
    g_v.tracked = var_index("tracked");
    g_v.planned = var_index("planned");
    g_v.picked = var_index("picked");
    g_v.confirmed = var_index("confirmed");
    g_v.resolved = var_index("resolved");
    g_v.numToOpen = var_index("numToOpen");
    g_v.mp = var_index("mp");
    g_v.act = var_index("act");
    g_v.obs = var_index("obs");
}

void ensure_core_once()
{
    if (g_core_init) return;
    g_core_init = true;
    std::string tmp = init_pid_tmp("privrelay_tlac");
    g_persist_key_file = fs::PathFromString(tmp) / fs::PathFromString("i2p_persist_key");
    std::atexit(cleanup_worker);

    g_peer_i2p_b64 = MakeValidI2PB64(999);
    g_tor_proxy = Proxy{LookupNumeric("127.0.0.1:" + std::to_string(TOR_PORT)), false};
    g_sam_proxy = Proxy{LookupNumeric("127.0.0.1:" + std::to_string(SAM_PORT)), false};

    const std::array<const char*, 2> i2p_hosts = {
        "udhdrtrcetjm5sxzskjyr5ztpeszydbh4dpl3pl4utgqqw2v4jna.b32.i2p",
        "guke26646662666266626662666266626662666266626662666a.b32.i2p",
    };
    const std::array<const char*, 2> onion_hosts = {
        "pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion",
        "kpgvmscirrdqpekbqjsvw5teanhatztpp2gl6eee4lqxwfx5agxcvbqd.onion",
    };
    for (int i = 0; i < PR_NUM_PEERS; ++i) {
        CNetAddr ni;
        if (!ni.SetSpecial(i2p_hosts[i])) std::abort();
        g_i2p_addrs[i] = CAddress{CService{ni, I2P_SAM31_PORT}, NODE_NONE};
        CNetAddr no;
        if (!no.SetSpecial(onion_hosts[i])) std::abort();
        g_onion_addrs[i] = CAddress{CService{no, 8333}, NODE_NONE};
        in_addr ia{};
        ia.s_addr = htonl((1u << 24) | (2u << 16) | (3u << 8) | static_cast<uint32_t>(4 + i));
        g_ipv4_addrs[i] = CAddress{CService{ia, 8333}, NODE_NONE};
    }

    CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
        return std::make_unique<DispatchSock>();
    };

    g_setup = std::make_unique<TestChain100Setup>();
    {
        LOCK(::cs_main);
        g_base_time = g_setup->m_node.chainman->ActiveChain().Tip()->GetBlockTime() + 60;
    }
    SetMockTime(std::chrono::seconds{g_base_time});

    const CPubKey pub = g_setup->coinbaseKey.GetPubKey();
    CScript spk1 = GetScriptForDestination(WitnessV0KeyHash(pub));
    CScript spk2 = GetScriptForDestination(PKHash(pub));
    CScript spk3 = GetScriptForDestination(WitnessV0KeyHash(pub));
    const auto& cb0 = g_setup->m_coinbase_txns[0];
    const auto& cb1 = g_setup->m_coinbase_txns[1];
    g_txs["tx1"] = MakeSignedTx(cb0, 0, spk1, cb0->vout[0].nValue - 10000, g_setup->coinbaseKey);
    g_txs["conf1"] = MakeSignedTx(cb0, 0, spk2, cb0->vout[0].nValue - 20000, g_setup->coinbaseKey);
    g_txs["tx2"] = MakeSignedTx(cb1, 0, spk3, cb1->vout[0].nValue - 10000, g_setup->coinbaseKey);
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.has_tor = as_bool(cur_var(g_v.hasTor));
    m.has_i2p = as_bool(cur_var(g_v.hasI2p));
    m.has_clearnet = as_bool(cur_var(g_v.hasClearnet));
    m.has_persist_i2p = as_bool(cur_var(g_v.hasPersistI2p));
    m.tor_ok_once = as_bool(cur_var(g_v.torOkOnce));
    m.unused_i2p = as_i32(cur_var(g_v.unusedI2p));
    m.i2p_trans_key_saved = as_bool(cur_var(g_v.i2pTransKeySaved));

    tlac_v vpPh = cur_var(g_v.pPhase);
    tlac_v vpTy = cur_var(g_v.pType);
    tlac_v vpNt = cur_var(g_v.pNet);
    tlac_v vpVp = cur_var(g_v.pViaProxy);
    tlac_v vpTr = cur_var(g_v.pHasTransI2p);
    tlac_v vpPe = cur_var(g_v.pUsedPersistI2p);
    tlac_v vpIn = cur_var(g_v.pSentInv);
    tlac_v vpTx = cur_var(g_v.pSentTx);
    tlac_v vpCf = cur_var(g_v.pConfirmed);
    tlac_v vpWd = cur_var(g_v.pWantDisc);

    for (int i = 0; i < PR_NUM_PEERS; ++i) {
        int k = i + 1;
        m.peers[i] = PeerObs{
            .phase = as_str(fcn_get_int(vpPh, k)),
            .type = as_str(fcn_get_int(vpTy, k)),
            .net = as_str(fcn_get_int(vpNt, k)),
            .via_proxy = fcn_bool_at(vpVp, k),
            .has_trans_i2p = fcn_bool_at(vpTr, k),
            .used_persist_i2p = fcn_bool_at(vpPe, k),
            .sent_inv = as_str(fcn_get_int(vpIn, k)),
            .sent_tx = fcn_bool_at(vpTx, k),
            .confirmed = fcn_bool_at(vpCf, k),
            .want_disc = fcn_bool_at(vpWd, k),
        };
    }

    m.tracked = to_str_set(cur_var(g_v.tracked));
    tlac_v vpl = cur_var(g_v.planned);
    tlac_v vpk = cur_var(g_v.picked);
    tlac_v vcf = cur_var(g_v.confirmed);
    tlac_v vrs = cur_var(g_v.resolved);
    for (int i = 0; i < PR_NUM_TXS; ++i) {
        const std::string t = (i == 0) ? "tx1" : "tx2";
        m.planned[t] = static_cast<int>(fcn_str_int(vpl, t.c_str()));
        m.picked[t] = static_cast<int>(fcn_str_int(vpk, t.c_str()));
        m.confirmed[t] = static_cast<int>(fcn_str_int(vcf, t.c_str()));
        m.resolved[t] = fcn_str_bool(vrs, t.c_str());
    }
    m.num_to_open = as_i32(cur_var(g_v.numToOpen));
    m.mp = to_str_set(cur_var(g_v.mp));

    tlac_v vo = cur_var(g_v.obs);
    m.obs_elig_nets = to_str_set(rec_get(vo, "eligNets"));
    m.obs_tor_proxy_clr = rec_bool(vo, "torProxyClr");
    m.obs_have_pending = rec_bool(vo, "havePending");
    m.obs_i2p_phase = rec_str(vo, "i2pPhase");

    tlac_v va = cur_var(g_v.act);
    m.act_k = rec_str(va, "k");
    m.act_p = static_cast<int>(rec_int(va, "p"));
    m.act_t = rec_str(va, "t");
    m.act_net = rec_str(va, "net");
    tlac_v vpr = rec_get(va, "prof");
    for (int j = 0; j < 4; ++j) m.act_prof[j] = fcn_bool_at(vpr, j + 1);
    return m;
}

std::string net_name(Network n)
{
    switch (n) {
    case NET_ONION: return "onion";
    case NET_I2P: return "i2p";
    case NET_IPV4: return "ipv4";
    default: return "other";
    }
}

struct Session {
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::unique_ptr<CNode> net_peer;
    std::array<PeerSlot, PR_NUM_PEERS> slots{};
    std::string persist_sess_id;
    int64_t mock_sec{0};
    bool last_op_ok{true};
    std::string last_err;

    void clear_slots()
    {
        for (auto& s : slots) {
            if (s.node) {
                if (peerman) peerman->FinalizeNode(*s.node);
                s.node->CloseSocketDisconnect();
                delete s.node;
                s.node = nullptr;
            }
            s = PeerSlot{};
        }
        if (net_peer) {
            if (peerman) peerman->FinalizeNode(*net_peer);
            net_peer->CloseSocketDisconnect();
            net_peer.reset();
        }
    }

    ~Session()
    {
        clear_slots();
        peerman.reset();
        connman.reset();
    }

    void configure_net(bool tor, bool i2p, bool clr, bool persist)
    {
        ResetNetbaseProxiesForHarness();
        g_reachable_nets.RemoveAll();
        if (tor) {
            g_reachable_nets.Add(NET_ONION);
            SetProxy(NET_ONION, g_tor_proxy);
        }
        if (i2p) {
            g_reachable_nets.Add(NET_I2P);
            SetProxy(NET_I2P, g_sam_proxy);
        }
        if (clr) {
            g_reachable_nets.Add(NET_IPV4);
        }
        if (persist && i2p) {
            if (!connman->m_i2p_sam_session) {
                std::error_code ec;
                fs::remove(g_persist_key_file, ec);
                connman->m_i2p_sam_session = std::make_unique<i2p::sam::Session>(
                    g_persist_key_file, g_sam_proxy, connman->m_interrupt_net);
                g_sam_connect_res = "OK";
                i2p::Connection init_conn;
                bool perr = false;
                if (!connman->m_i2p_sam_session->Connect(g_i2p_addrs[0], init_conn, perr)) std::abort();
                LOCK(connman->m_i2p_sam_session->m_mutex);
                persist_sess_id = connman->m_i2p_sam_session->m_session_id;
            }
        } else {
            connman->m_i2p_sam_session.reset();
            persist_sess_id.clear();
        }
        if (!i2p) {
            LOCK(connman->m_unused_i2p_sessions_mutex);
            while (!connman->m_unused_i2p_sessions.empty()) connman->m_unused_i2p_sessions.pop();
        }
    }

    void setup_net_peer()
    {
        in_addr ia{};
        ia.s_addr = htonl((10u << 24) | 99u);
        CAddress addr{CService{ia, 8333}, ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
        NodeId id = connman->GetNewNodeId();
        net_peer = std::make_unique<CNode>(
            id, std::make_unique<ZeroSock>(), addr, 1, 99999, CAddress{}, "",
            ConnectionType::INBOUND, false, 99999, CNodeOptions{.use_v2transport = false});
        net_peer->AddRef();
        peerman->InitializeNode(*net_peer, ServiceFlags(NODE_NETWORK | NODE_WITNESS));
        connman->FlushSendBuffer(*net_peer);
        LOCK(NetEventsInterface::g_msgproc_mutex);
        connman->ReceiveMsgFrom(*net_peer, NetMsg::Make(NetMsgType::VERSION, int32_t{PROTOCOL_VERSION},
            Using<CustomUintFormatter<8>>(ServiceFlags(NODE_NETWORK | NODE_WITNESS)), mock_sec,
            uint64_t{0}, CNetAddr::V1(CService{}), uint64_t{0}, CNetAddr::V1(CService{}),
            uint64_t{77777}, std::string{"/netpeer/"}, int32_t{0}, true));
        net_peer->fPauseSend = false;
        connman->ProcessMessagesOnce(*net_peer);
        connman->FlushSendBuffer(*net_peer);
        connman->ReceiveMsgFrom(*net_peer, NetMsg::Make(NetMsgType::VERACK));
        net_peer->fPauseSend = false;
        connman->ProcessMessagesOnce(*net_peer);
        connman->FlushSendBuffer(*net_peer);
        g_sent.clear();
    }

    void reset(const ModelObs& init_obs)
    {
        ensure_core_once();
        clear_slots();
        peerman.reset();
        connman.reset();
        g_socks5_interrupt.reset();
        {
            LOCK(::cs_main);
            LOCK(g_setup->m_node.mempool->cs);
            for (const auto& [_, tx] : g_txs) {
                g_setup->m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::EXPIRY);
            }
        }
        mock_sec = g_base_time;
        SetMockTime(std::chrono::seconds{mock_sec});
        last_op_ok = true;
        g_sam_connect_res = "OK";
        g_spy = SockSpy{};
        g_sent.clear();

        connman = std::make_unique<ConnmanTestMsg>(
            0x1337, 0x1337, *g_setup->m_node.addrman, *g_setup->m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.private_broadcast = true;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(
            *connman, *g_setup->m_node.addrman, nullptr,
            *g_setup->m_node.chainman, *g_setup->m_node.mempool, *g_setup->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        CaptureMessage = [](const CAddress&, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back(SentMsg{-1, type, {data.begin(), data.end()}});
        };

        configure_net(init_obs.has_tor, init_obs.has_i2p, init_obs.has_clearnet, init_obs.has_persist_i2p);
        setup_net_peer();
    }

    std::string find_tx_name(const CTransactionRef& tx) const
    {
        for (const auto& [name, ref] : g_txs) {
            if (ref->GetWitnessHash() == tx->GetWitnessHash()) return name;
        }
        return "none";
    }

    bool apply(const ModelObs& cur)
    {
        last_op_ok = true;
        last_err.clear();
        g_spy = SockSpy{};
        g_sam_connect_res = "OK";
        g_sent.clear();
        const std::string& act = cur.act_k;

        if (act == "SetNetConfig") {
            configure_net(cur.act_prof[0], cur.act_prof[1], cur.act_prof[2], cur.act_prof[3]);
            return true;
        }
        if (act == "AddTx") {
            auto it = g_txs.find(cur.act_t);
            if (it == g_txs.end()) return false;
            auto err = peerman->InitiateTxBroadcastPrivate(it->second);
            last_op_ok = (err == node::TransactionError::OK);
            return true;
        }
        if (act == "OpenPrivConn") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node != nullptr) return false;
            std::optional<Proxy> proxy_override;
            CAddress addr;
            if (cur.act_net == "i2p") {
                addr = g_i2p_addrs[idx];
            } else if (cur.act_net == "onion") {
                addr = g_onion_addrs[idx];
            } else if (cur.act_net == "ipv4") {
                proxy_override = connman->m_private_broadcast.ProxyForIPv4or6();
                if (!proxy_override.has_value()) {
                    last_op_ok = false;
                    return true;
                }
                addr = g_ipv4_addrs[idx];
            } else {
                return false;
            }
            CNode* pnode = connman->ConnectNode(
                addr, nullptr, false, ConnectionType::PRIVATE_BROADCAST, false, proxy_override);
            if (!pnode) {
                last_op_ok = false;
                last_err = "ConnectNode returned null for net=" + cur.act_net +
                           " addr=" + addr.ToStringAddrPort() +
                           " hasProxy=" + std::to_string(GetProxy(addr.GetNetwork()).has_value()) +
                           " spySam=" + std::to_string(g_spy.used_sam) +
                           " spyTor=" + std::to_string(g_spy.used_tor) +
                           " spyDir=" + std::to_string(g_spy.used_direct);
                return true;
            }
            connman->m_private_broadcast.NumToOpenSub(1);
            peerman->InitializeNode(*pnode, NODE_NONE);
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                peerman->SendMessages(*pnode);
            }
            connman->FlushSendBuffer(*pnode);
            slots[idx].node = pnode;
            slots[idx].via_proxy = (g_spy.used_sam || g_spy.used_tor) && !g_spy.used_direct;
            slots[idx].used_persist_i2p = g_spy.used_sam && !persist_sess_id.empty() &&
                                          (g_spy.last_sam_connect_id == persist_sess_id);
            slots[idx].sent_tx = false;
            slots[idx].ping_nonce = 0;
            return true;
        }
        if (act == "OpenPrivI2pFail") {
            g_sam_connect_res = "CANT_REACH_PEER";
            CNode* pnode = connman->ConnectNode(
                g_i2p_addrs[0], nullptr, false, ConnectionType::PRIVATE_BROADCAST, false, std::nullopt);
            last_op_ok = (pnode == nullptr);
            if (pnode) {
                pnode->CloseSocketDisconnect();
                delete pnode;
            }
            return true;
        }
        if (act == "OpenFullConn") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node != nullptr) return false;
            CAddress addr = (cur.act_net == "i2p") ? g_i2p_addrs[idx] : g_onion_addrs[idx];
            CNode* pnode = connman->ConnectNode(
                addr, nullptr, false, ConnectionType::OUTBOUND_FULL_RELAY, false, std::nullopt);
            if (!pnode) {
                last_op_ok = false;
                return true;
            }
            peerman->InitializeNode(*pnode, ServiceFlags(NODE_NETWORK | NODE_WITNESS));
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                peerman->SendMessages(*pnode);
            }
            connman->FlushSendBuffer(*pnode);
            slots[idx].node = pnode;
            slots[idx].via_proxy = (g_spy.used_sam || g_spy.used_tor) && !g_spy.used_direct;
            slots[idx].used_persist_i2p = g_spy.used_sam && !persist_sess_id.empty() &&
                                          (g_spy.last_sam_connect_id == persist_sess_id);
            slots[idx].sent_tx = false;
            slots[idx].ping_nonce = 0;
            return true;
        }
        if (act == "RecvVersionOk" || act == "RecvVersionNoRelay") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node == nullptr) return false;
            CNode* pnode = slots[idx].node;
            bool relay = (act == "RecvVersionOk");
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ReceiveMsgFrom(*pnode, NetMsg::Make(NetMsgType::VERSION, int32_t{PROTOCOL_VERSION},
                Using<CustomUintFormatter<8>>(ServiceFlags(NODE_NETWORK | NODE_WITNESS)), mock_sec,
                uint64_t{0}, CNetAddr::V1(CService{}), uint64_t{0}, CNetAddr::V1(CService{}),
                static_cast<uint64_t>(10000 + pnode->GetId()), std::string{"/peer/"}, int32_t{0}, relay));
            pnode->fPauseSend = false;
            connman->ProcessMessagesOnce(*pnode);
            connman->FlushSendBuffer(*pnode);
            bool sent_inv = std::ranges::any_of(g_sent, [](const SentMsg& sm) { return sm.type == NetMsgType::INV; });
            if (sent_inv) {
                last_op_ok = false;
                last_err = "unexpected INV on VERSION";
            }
            if (act == "RecvVersionOk" && pnode->fDisconnect.load()) {
                last_err = "fDisconnect after VERSION nVer=" + std::to_string(pnode->nVersion.load()) +
                           " priv=" + std::to_string(pnode->IsPrivateBroadcastConn()) +
                           " sent=" + std::to_string(g_sent.size());
            }
            return true;
        }
        if (act == "RecvVerack") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node == nullptr) return false;
            CNode* pnode = slots[idx].node;
            mock_sec += 1;
            SetMockTime(std::chrono::seconds{mock_sec});
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ReceiveMsgFrom(*pnode, NetMsg::Make(NetMsgType::VERACK));
            pnode->fPauseSend = false;
            connman->ProcessMessagesOnce(*pnode);
            connman->FlushSendBuffer(*pnode);
            if (pnode->IsPrivateBroadcastConn()) {
                bool sent_inv = std::ranges::any_of(g_sent, [](const SentMsg& sm) { return sm.type == NetMsgType::INV; });
                bool expect_inv = (cur.peers[idx].sent_inv != "none");
                if (sent_inv != expect_inv) last_op_ok = false;
            }
            return true;
        }
        if (act == "RecvGetData") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node == nullptr) return false;
            CNode* pnode = slots[idx].node;
            const auto tx_opt = PrivRelayStore(*peerman).GetTxForNode(pnode->GetId());
            if (!tx_opt) {
                last_op_ok = false;
                return true;
            }
            LOCK(NetEventsInterface::g_msgproc_mutex);
            std::vector<CInv> invs{CInv{MSG_TX, (*tx_opt)->GetHash().ToUint256()}};
            connman->ReceiveMsgFrom(*pnode, NetMsg::Make(NetMsgType::GETDATA, invs));
            pnode->fPauseSend = false;
            connman->ProcessMessagesOnce(*pnode);
            connman->FlushSendBuffer(*pnode);
            bool sent_tx = false;
            bool sent_ping = false;
            for (const auto& sm : g_sent) {
                if (sm.type == NetMsgType::TX) sent_tx = true;
                if (sm.type == NetMsgType::PING && sm.data.size() >= 8) {
                    SpanReader sr{sm.data};
                    uint64_t nonce = 0;
                    sr >> nonce;
                    slots[idx].ping_nonce = nonce;
                    sent_ping = true;
                }
            }
            slots[idx].sent_tx = sent_tx && sent_ping;
            if (!slots[idx].sent_tx) last_op_ok = false;
            return true;
        }
        if (act == "RecvPong") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node == nullptr) return false;
            CNode* pnode = slots[idx].node;
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ReceiveMsgFrom(*pnode, NetMsg::Make(NetMsgType::PONG, slots[idx].ping_nonce));
            pnode->fPauseSend = false;
            connman->ProcessMessagesOnce(*pnode);
            connman->FlushSendBuffer(*pnode);
            return true;
        }
        if (act == "FinalizePeer") {
            int idx = cur.act_p - 1;
            if (idx < 0 || idx >= PR_NUM_PEERS || slots[idx].node == nullptr) return false;
            CNode* pnode = slots[idx].node;
            peerman->FinalizeNode(*pnode);
            pnode->CloseSocketDisconnect();
            delete pnode;
            slots[idx] = PeerSlot{};
            return true;
        }
        if (act == "NetReceiveTx" || act == "NetReceiveConflict") {
            auto it = g_txs.find(cur.act_t);
            if (it == g_txs.end()) return false;
            LOCK(NetEventsInterface::g_msgproc_mutex);
            connman->ReceiveMsgFrom(*net_peer, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*it->second)));
            net_peer->fPauseSend = false;
            connman->ProcessMessagesOnce(*net_peer);
            connman->FlushSendBuffer(*net_peer);
            if (!g_setup->m_node.mempool->exists(it->second->GetHash())) {
                LOCK(::cs_main);
                auto res = g_setup->m_node.chainman->ProcessTransaction(it->second, true);
                last_err = "tx=" + cur.act_t + " ibd=" + std::to_string(g_setup->m_node.chainman->IsInitialBlockDownload()) +
                           " peerConn=" + std::to_string(net_peer->fSuccessfullyConnected.load()) +
                           " peerDisc=" + std::to_string(net_peer->fDisconnect.load()) +
                           " testAccept=" + res.m_state.ToString();
            }
            return true;
        }
        if (act == "ReattemptStale") {
            mock_sec += 6 * 60;
            SetMockTime(std::chrono::seconds{mock_sec});
            CScheduler dummy_sched;
            PrivRelayReattempt(*peerman, dummy_sched);
            return true;
        }
        if (act == "AbortTx") {
            auto it = g_txs.find(cur.act_t);
            if (it == g_txs.end()) return false;
            auto removed = peerman->AbortPrivateBroadcast(it->second->GetHash().ToUint256());
            last_op_ok = (removed.size() == 1);
            return true;
        }
        return false;
    }

    bool check_state(const ModelObs& m, size_t step, const char* act, bool abort_on_fail) const
    {
        if (!last_op_ok) {
            return mismatch(abort_on_fail, "step %zu (%s): op failed in Core (%s)", step, act, last_err.c_str());
        }

        const int c_open = static_cast<int>(connman->m_private_broadcast.NumToOpen());
        const bool c_tor_ok = connman->m_private_broadcast.m_outbound_tor_ok_at_least_once.load();
        const bool c_proxy_clr = connman->m_private_broadcast.ProxyForIPv4or6().has_value();
        int c_unused = 0;
        {
            LOCK(connman->m_unused_i2p_sessions_mutex);
            c_unused = static_cast<int>(connman->m_unused_i2p_sessions.size());
        }

        std::set<std::string> c_elig;
        if (g_reachable_nets.Contains(NET_ONION)) {
            c_elig.insert("onion");
            if (c_proxy_clr && g_reachable_nets.Contains(NET_IPV4)) c_elig.insert("ipv4");
        }
        if (g_reachable_nets.Contains(NET_I2P)) c_elig.insert("i2p");

        std::optional<Proxy> probe_proxy;
        auto picked_net = connman->m_private_broadcast.PickNetwork(probe_proxy);
        if (c_elig.empty()) {
            if (picked_net.has_value() || probe_proxy.has_value()) {
                return mismatch(abort_on_fail, "step %zu (%s): PickNetwork returned value when empty", step, act);
            }
        } else {
            if (!picked_net.has_value() || !c_elig.contains(net_name(*picked_net))) {
                return mismatch(abort_on_fail, "step %zu (%s): PickNetwork unexpected net", step, act);
            }
            if (probe_proxy.has_value() != (*picked_net == NET_IPV4)) {
                return mismatch(abort_on_fail, "step %zu (%s): PickNetwork proxy_override mismatch", step, act);
            }
        }

        if (c_open != m.num_to_open || c_tor_ok != m.tor_ok_once || c_proxy_clr != m.obs_tor_proxy_clr ||
            c_unused != m.unused_i2p || c_elig != m.obs_elig_nets) {
            return mismatch(
                abort_on_fail,
                "step %zu (%s) net mismatch: open=%d/%d torOk=%d/%d prxClr=%d/%d unused=%d/%d eligSz=%zu/%zu err=%s",
                step, act, m.num_to_open, c_open, (int)m.tor_ok_once, (int)c_tor_ok,
                (int)m.obs_tor_proxy_clr, (int)c_proxy_clr, m.unused_i2p, c_unused,
                m.obs_elig_nets.size(), c_elig.size(), last_err.c_str());
        }

        PrivateBroadcast& pb = PrivRelayStore(*peerman);
        bool c_have_pending = pb.HavePendingTransactions();
        if (c_have_pending != m.obs_have_pending) {
            return mismatch(abort_on_fail, "step %zu (%s): havePending=%d/%d",
                            step, act, (int)m.obs_have_pending, (int)c_have_pending);
        }

        bool any_trans_i2p_ready = (c_unused > 0);
        bool any_trans_key_disk = false;
        for (int i = 0; i < PR_NUM_PEERS; ++i) {
            const auto& sl = slots[i];
            const auto& mp_peer = m.peers[i];
            if (sl.node == nullptr) {
                if (mp_peer.phase != "free") {
                    return mismatch(abort_on_fail, "step %zu (%s): peer %d null vs phase %s",
                                    step, act, i + 1, mp_peer.phase.c_str());
                }
                continue;
            }
            if (mp_peer.phase == "free") {
                return mismatch(abort_on_fail, "step %zu (%s): peer %d active vs free", step, act, i + 1);
            }
            bool c_conn = sl.node->fSuccessfullyConnected.load();
            bool c_disc = sl.node->fDisconnect.load();
            bool c_priv = sl.node->IsPrivateBroadcastConn();
            bool c_trans = false;
            {
                LOCK(sl.node->m_sock_mutex);
                if (sl.node->m_i2p_sam_session) {
                    c_trans = true;
                    LOCK(sl.node->m_i2p_sam_session->m_mutex);
                    if (!sl.node->m_i2p_sam_session->m_session_id.empty()) any_trans_i2p_ready = true;
                    if (!sl.node->m_i2p_sam_session->m_private_key_file.empty()) any_trans_key_disk = true;
                }
            }
            auto opt_tx = pb.GetTxForNode(sl.node->GetId());
            std::string c_sent_inv = opt_tx.has_value() ? find_tx_name(*opt_tx) : "none";
            bool c_conf = false;
            if (opt_tx.has_value()) {
                LOCK(pb.m_mutex);
                if (auto st = pb.GetSendStatusByNode(sl.node->GetId())) {
                    c_conf = st->send_status.confirmed.has_value();
                }
            }
            if (c_conn != (mp_peer.phase == "conn") ||
                c_disc != mp_peer.want_disc ||
                c_priv != (mp_peer.type == "priv") ||
                c_trans != mp_peer.has_trans_i2p ||
                sl.used_persist_i2p != mp_peer.used_persist_i2p ||
                sl.via_proxy != mp_peer.via_proxy ||
                c_sent_inv != mp_peer.sent_inv ||
                sl.sent_tx != mp_peer.sent_tx ||
                c_conf != mp_peer.confirmed) {
                return mismatch(
                    abort_on_fail,
                    "step %zu (%s) peer %d mismatch: conn=%d/%d disc=%d/%d priv=%d/%d tr=%d/%d pe=%d/%d vp=%d/%d inv=%s/%s tx=%d/%d cf=%d/%d",
                    step, act, i + 1,
                    (int)(mp_peer.phase == "conn"), (int)c_conn,
                    (int)mp_peer.want_disc, (int)c_disc,
                    (int)(mp_peer.type == "priv"), (int)c_priv,
                    (int)mp_peer.has_trans_i2p, (int)c_trans,
                    (int)mp_peer.used_persist_i2p, (int)sl.used_persist_i2p,
                    (int)mp_peer.via_proxy, (int)sl.via_proxy,
                    mp_peer.sent_inv.c_str(), c_sent_inv.c_str(),
                    (int)mp_peer.sent_tx, (int)sl.sent_tx,
                    (int)mp_peer.confirmed, (int)c_conf);
            }
        }

        std::string c_i2p_phase = any_trans_i2p_ready ? "READY" : "IDLE";
        if (c_i2p_phase != m.obs_i2p_phase || any_trans_key_disk != m.i2p_trans_key_saved) {
            return mismatch(abort_on_fail, "step %zu (%s) i2p mismatch: phase=%s/%s keyDisk=%d/%d",
                            step, act, m.obs_i2p_phase.c_str(), c_i2p_phase.c_str(),
                            (int)m.i2p_trans_key_saved, (int)any_trans_key_disk);
        }

        {
            LOCK(pb.m_mutex);
            for (int i = 0; i < PR_NUM_TXS; ++i) {
                const std::string t = (i == 0) ? "tx1" : "tx2";
                auto it = pb.m_transactions.find(g_txs.at(t));
                bool c_tr = (it != pb.m_transactions.end());
                int c_pl = 0, c_pk = 0, c_cf = 0;
                bool c_rs = false;
                if (c_tr) {
                    c_pl = static_cast<int>(it->second.planned_sends);
                    c_pk = static_cast<int>(it->second.send_statuses.size());
                    for (const auto& ss : it->second.send_statuses) {
                        if (ss.confirmed.has_value()) ++c_cf;
                    }
                    c_rs = it->second.resolved;
                }
                if (c_tr != m.tracked.contains(t) ||
                    c_pl != m.planned.at(t) ||
                    c_pk != m.picked.at(t) ||
                    c_cf != m.confirmed.at(t) ||
                    c_rs != m.resolved.at(t)) {
                    return mismatch(
                        abort_on_fail,
                        "step %zu (%s) tx %s mismatch: tr=%d/%d pl=%d/%d pk=%d/%d cf=%d/%d rs=%d/%d",
                        step, act, t.c_str(),
                        (int)m.tracked.contains(t), (int)c_tr,
                        m.planned.at(t), c_pl, m.picked.at(t), c_pk,
                        m.confirmed.at(t), c_cf, (int)m.resolved.at(t), (int)c_rs);
                }
            }
        }

        for (const auto& [name, tx] : g_txs) {
            if (name == "tx2" && PR_NUM_TXS < 2) continue;
            bool c_in_mp = g_setup->m_node.mempool->exists(tx->GetHash());
            bool m_in_mp = m.mp.contains(name);
            if (c_in_mp != m_in_mp) {
                return mismatch(abort_on_fail, "step %zu (%s) mp %s mismatch: %d/%d (%s)",
                                step, act, name.c_str(), (int)m_in_mp, (int)c_in_mp, last_err.c_str());
            }
        }
        return true;
    }
};

int run_bfs_mode()
{
    Session sess;
    return run_bfs(
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            sess.reset(init_obs);
            return sess.check_state(init_obs, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            ModelObs cur = read_model_obs();
            if ("Do" + cur.act_k != act) {
                return mismatch(false, "action mismatch: rec=%s vs %s", cur.act_k.c_str(), act);
            }
            if (!sess.apply(cur)) {
                return mismatch(false, "apply failed for action: %s", act);
            }
            return sess.check_state(cur, step_idx, act, false);
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    Session sess;
    return run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            sess.reset(init_obs);
            sess.check_state(init_obs, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            ModelObs cur = read_model_obs();
            if (!sess.apply(cur)) mismatch(true, "apply failed: %s", act);
            sess.check_state(cur, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_mode)
