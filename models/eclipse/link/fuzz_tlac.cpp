#include "../../../tools/fuzz_tlac_common.h"

#include <arpa/inet.h>
#include <algorithm>
#include <array>
#include <cctype>
#include <cstring>
#include <filesystem>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_set>
#include <vector>

#include <addrdb.h>
#include <banman.h>
#include <blockencodings.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <hash.h>
#include <logging.h>
#include <net_permissions.h>
#include <netaddress.h>
#include <netbase.h>
#include <netgroup.h>
#include <node/connection_types.h>
#include <node/eviction.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <protocol.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <util/fs.h>
#include <util/sock.h>
#include <util/threadinterrupt.h>
#include <util/time.h>

#include <condition_variable>
#include <thread>

#define private public
#define protected public
#include <addrman.h>
#include <addrman_impl.h>
#include <net.h>
#undef private
#undef protected

#include <net_processing.h>
#include <netmessagemaker.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <validation.h>
#include <validationinterface.h>

#ifndef ECLIPSE_MODE
#define ECLIPSE_MODE "restart"
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"eclipse_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;

bool g_select_filter_active{false};
std::optional<CService> g_select_target;

class StepInterrupt : public CThreadInterrupt
{
public:
    std::mutex m;
    std::condition_variable cv;
    std::atomic<bool> stop{false};
    bool go{false};
    size_t parks{0};

    bool interrupted() const override { return stop.load(); }
    explicit operator bool() const override { return stop.load(); }
    void operator()() override
    {
        std::lock_guard lk(m);
        stop = true;
        cv.notify_all();
    }
    void reset() override { stop = false; }
    bool sleep_for(Clock::duration d) override
    {
        if (d != std::chrono::milliseconds{500}) return !stop.load();
        std::unique_lock lk(m);
        ++parks;
        cv.notify_all();
        cv.wait(lk, [&] { return go || stop.load(); });
        go = false;
        return !stop.load();
    }
};

constexpr ServiceFlags FULL_SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr uint64_t CMPCT_NONCE{0x1234567890abcdefULL};
constexpr size_t MAX_STEPS = 120;
constexpr int64_t BASE_TIME = 1700000000;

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

CAddress MakeAddr(uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint16_t port = 8333)
{
    return CAddress{MakeSvc(a, b, c, d, port), FULL_SERVICES};
}

CNetAddr MakeIPv6(std::array<uint8_t, 16> bytes)
{
    in6_addr ia{};
    std::memcpy(ia.s6_addr, bytes.data(), sizeof(ia.s6_addr));
    return CNetAddr{ia};
}

CAddress MakeAddrV6(uint8_t grp, uint8_t host, uint16_t port = 8333)
{
    return CAddress{CService{MakeIPv6({0x26, 0x06, 0x47, grp, 0, host, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), port}, FULL_SERVICES};
}

CAddress MakeAddrHeNet(uint8_t grp, uint8_t host, uint16_t port = 8333)
{
    return CAddress{CService{MakeIPv6({0x20, 0x01, 0x04, 0x70, grp, host, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), port}, FULL_SERVICES};
}

CAddress MakeAddrCJDNS(uint8_t b1, uint8_t b2, uint16_t port = 8333)
{
    DataStream ds{};
    std::array<std::byte, 18> raw{
        std::byte{0x06}, std::byte{0x10},
        std::byte{0xfc}, std::byte{0x00}, std::byte{b1}, std::byte{b2},
        std::byte{0}, std::byte{0}, std::byte{0}, std::byte{0},
        std::byte{0}, std::byte{0}, std::byte{0}, std::byte{0},
        std::byte{0}, std::byte{0}, std::byte{0}, std::byte{1}};
    ds.write(raw);
    CNetAddr a;
    ds >> CAddress::V2_NETWORK(a);
    return CAddress{CService{a, port}, FULL_SERVICES};
}

CAddress MakeAddrSpecial(std::string_view host, uint16_t port = 8333)
{
    CNetAddr a;
    if (!a.SetSpecial(host)) std::abort();
    return CAddress{CService{a, port}, FULL_SERVICES};
}

void AddWitnessCommitment(CMutableTransaction& cb, const std::vector<CTransactionRef>& vtx)
{
    CBlock tmp;
    tmp.vtx = vtx;
    uint256 wroot = BlockWitnessMerkleRoot(tmp);
    std::vector<unsigned char> nonce(32, 0);
    cb.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{nonce}};
    uint256 h;
    CHash256().Write(wroot).Write(nonce).Finalize(h);
    CScript s;
    s.resize(38);
    s[0] = OP_RETURN;
    s[1] = 0x24;
    s[2] = 0xaa;
    s[3] = 0x21;
    s[4] = 0xa9;
    s[5] = 0xed;
    std::copy(h.begin(), h.end(), s.begin() + 6);
    cb.vout.emplace_back(0, s);
}

struct Observed {
    std::map<std::string, std::string> conn;
    std::set<std::string> am_new;
    std::set<std::string> am_tried;
    std::set<std::string> am_coll;
    std::set<std::string> anchors;
    int restarts{0};
    bool restarting{false};
    int tip{0};
    int best_hdr{0};
    std::map<std::string, int> peer_sync_h;
    std::map<int, std::set<std::string>> in_flight;
    std::map<std::string, bool> prot;
    bool try_extra{false};
    std::map<std::string, int> last_ann;
    std::map<std::string, int> last_blk;
    std::map<std::string, std::string> evict_cause;
    std::vector<std::string> hb_peers;
    std::set<std::string> pb_peers;
    std::string sync_peer{"none"};
    std::string hs_phase{"NONE"};
    int hs_work{0};
    int hs_comm{0};
    int hs_buf{0};
    std::string inb_phase{"idle"};
    std::string inb_victim{"none"};
};

struct EclipseConnman : public ConnmanTestMsg {
    using ConnmanTestMsg::ConnmanTestMsg;

    void RemoveTestNode(CNode& node)
    {
        LOCK(m_nodes_mutex);
        auto it = std::find(m_nodes.begin(), m_nodes.end(), &node);
        if (it != m_nodes.end()) {
            m_nodes.erase(it);
            if (node.IsManualOrFullOutboundConn()) {
                auto& cnt = m_network_conn_counts[node.addr.GetNetwork()];
                if (cnt > 0) --cnt;
            }
        }
    }
};

struct EclipseHarness {
    std::string mode{ECLIPSE_MODE};
    std::unique_ptr<TestingSetup> basic_setup;
    std::unique_ptr<TestChain100Setup> chain_setup;
    TestingSetup* setup{nullptr};

    NetGroupManager ngm;
    std::unique_ptr<AddrMan> am;
    std::unique_ptr<EclipseConnman> connman;
    std::unique_ptr<PeerManager> peerman;
    std::shared_ptr<StepInterrupt> opener_intr;
    std::thread opener_thread;

    fs::path anchors_path;
    fs::path anchors_probe_path;

    std::vector<std::string> peer_names;
    std::map<std::string, CAddress> addrs;
    std::map<std::string, CNetAddr> srcs;
    std::map<std::string, CNode*> nodes;
    std::vector<CNode*> fillers;

    NodeId next_id{0};
    uint64_t nonce_seq{1};
    uint32_t block_tag{1};
    NodeSeconds now{};
    NodeSeconds t0{};

    const CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    int base_height{0};
    CScript spk;
    CScript p2wsh_redeem;
    CScript p2wsh_spk;

    CBlock blk1;
    uint256 hashBlk1;

    CBlockHeader advHdr1;
    CBlock blk1a;
    CBlock blk1b;
    CBlock blk1c;
    CBlock blk2;
    uint256 hashAdv1;
    uint256 hashBlk1a;
    uint256 hashBlk1b;
    uint256 hashBlk1c;
    uint256 hashBlk2;
    CTransactionRef tx1;
    CTransactionRef tx_wrong;

    int restarts{0};
    bool restarting{false};

    std::mutex log_mtx;
    std::vector<std::string> step_logs;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    std::map<std::string, bool> prot_flag;
    std::map<std::string, std::string> evict_flag;
    std::map<std::string, bool> pb_flag;
    std::vector<std::string> hb_order;
    std::string sync_peer{"none"};
    std::string inb_phase{"idle"};
    std::string inb_victim{"none"};
    int hs_comm{0};
    int hs_buf{0};
    int hs_work{0};
    std::string hs_phase{"NONE"};
    NodeSeconds last_tip_reset{};
    size_t reset_iters{0};

    EclipseHarness() : ngm(NetGroupManager::NoAsmap())
    {
        const std::string& tdir = tlac_common::global_tmp().ensure("eclipse_tlac");
        anchors_path = fs::PathFromString(tdir + "/anchors.dat");
        anchors_probe_path = fs::PathFromString(tdir + "/anchors_probe.dat");
        spk = CScript() << OP_TRUE;
        p2wsh_redeem = CScript() << OP_DROP << OP_TRUE;
        uint256 rh;
        CSHA256().Write(p2wsh_redeem.data(), p2wsh_redeem.size()).Finalize(rh.begin());
        p2wsh_spk = CScript() << OP_0 << std::vector<unsigned char>(rh.begin(), rh.end());

        g_reachable_nets.Add(NET_IPV4);
        g_reachable_nets.Add(NET_IPV6);
        g_reachable_nets.Add(NET_ONION);
        g_reachable_nets.Add(NET_I2P);
        g_reachable_nets.Add(NET_CJDNS);
        fListen = false;
        CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
            return std::make_unique<ZeroSock>();
        };

        if (mode == "restart") {
            peer_names = {"h1", "a1", "a2"};
            FindRestartAddrs();
        } else if (mode == "rotation") {
            peer_names = {"h1", "a1", "a2", "a3"};
            addrs["h1"] = MakeAddrV6(1, 1);
            addrs["a1"] = MakeAddrHeNet(0x10, 1);
            addrs["a2"] = MakeAddrV6(2, 1);
            addrs["a3"] = MakeAddrHeNet(0x20, 1);
        } else {
            peer_names = {"h1", "a1", "a2"};
            addrs["h1"] = MakeAddrSpecial("pg6mmjiyjmcrsslvykfwnntlaru7p5svn6y2ymmju6nubxndf4pscryd.onion");
            addrs["a1"] = MakeAddrSpecial("ukeu3k5oycgaauneqgtnvselmt4yemvoilkln7jpvamvfx7dnkdq.b32.i2p");
            addrs["a2"] = MakeAddrCJDNS(1, 1);
        }
    }

    ~EclipseHarness()
    {
        TeardownNet();
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
        std::error_code ec;
        fs::remove(anchors_path, ec);
        fs::remove(anchors_probe_path, ec);
        CreateSock = [](int, int, int) -> std::unique_ptr<Sock> {
            return std::make_unique<ZeroSock>();
        };
    }

    void EnsureLog()
    {
        if (log_registered) return;
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().EnableCategory(BCLog::CMPCTBLOCK);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        step_logs.clear();
    }

    static bool LineNamesPeer(const std::string& s, NodeId id)
    {
        const std::string tag = "peer=" + std::to_string(id);
        for (size_t pos = s.find(tag); pos != std::string::npos; pos = s.find(tag, pos + 1)) {
            size_t end = pos + tag.size();
            if (end >= s.size() || !std::isdigit(static_cast<unsigned char>(s[end]))) return true;
        }
        return false;
    }

    bool LogHasFor(const std::string& needle, const CNode* node)
    {
        if (!node) return false;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& s : step_logs) {
            if (s.find(needle) != std::string::npos && LineNamesPeer(s, node->GetId())) return true;
        }
        return false;
    }

    void FindRestartAddrs()
    {
        AddrMan probe{ngm, true, 0};
        const uint256& key = probe.m_impl->nKey;
        CNetAddr src_h = MakeIPv6({0x26, 0x07, 0x01, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1});
        CNetAddr src_a1 = MakeIPv4(3, 2, 0, 1);
        CNetAddr src_a2 = MakeIPv4(3, 3, 0, 1);

        std::map<std::pair<int, int>, CAddress> by_tried;
        for (int b = 1; b <= 200; ++b) {
            for (int c = 1; c <= 12; ++c) {
                CAddress a = MakeAddrV6(static_cast<uint8_t>(b), static_cast<uint8_t>(c));
                AddrInfo ai{a, src_h};
                int tb = ai.GetTriedBucket(key, ngm);
                int tp = ai.GetBucketPosition(key, false, tb);
                by_tried.try_emplace({tb, tp}, a);
            }
        }
        bool found = false;
        int h_tb = -1, h_tp = -1;
        for (int c = 1; c <= 200 && !found; ++c) {
            for (int d = 1; d <= 20 && !found; ++d) {
                CAddress a2 = MakeAddr(12, 1, static_cast<uint8_t>(c), static_cast<uint8_t>(d));
                AddrInfo bi{a2, src_a2};
                int tb = bi.GetTriedBucket(key, ngm);
                int tp = bi.GetBucketPosition(key, false, tb);
                auto it = by_tried.find({tb, tp});
                if (it != by_tried.end()) {
                    addrs["h1"] = it->second;
                    addrs["a2"] = a2;
                    h_tb = tb;
                    h_tp = tp;
                    found = true;
                }
            }
        }
        for (int c = 1; c <= 200; ++c) {
            CAddress a1 = MakeAddr(12, 1, static_cast<uint8_t>(c), 99);
            if (static_cast<CService>(a1) == static_cast<CService>(addrs["a2"])) continue;
            AddrInfo ci{a1, src_a1};
            int tb = ci.GetTriedBucket(key, ngm);
            int tp = ci.GetBucketPosition(key, false, tb);
            if (tb != h_tb || tp != h_tp) {
                addrs["a1"] = a1;
                break;
            }
        }
        srcs["h1"] = src_h;
        srcs["a1"] = src_a1;
        srcs["a2"] = src_a2;
    }

    void EnsureSetup()
    {
        if (mode == "restart") {
            if (!basic_setup) {
                basic_setup = std::make_unique<TestingSetup>(
                    ChainType::REGTEST,
                    TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = false, .setup_validation_interface = true});
                basic_setup->m_node.peerman.reset();
            }
            setup = basic_setup.get();
            EnsureLog();
        } else {
            if (!chain_setup || reset_iters >= 120) {
                TeardownNet();
                if (log_registered) {
                    LogInstance().DeleteCallback(log_it);
                    log_registered = false;
                }
                chain_setup.reset();
                chain_setup = std::make_unique<TestChain100Setup>(
                    ChainType::REGTEST,
                    TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = true, .setup_validation_interface = true});
                chain_setup->m_node.peerman.reset();
                reset_iters = 0;
            }
            setup = chain_setup.get();
            EnsureLog();
            ++reset_iters;
        }
    }

    void StartOpener()
    {
        opener_intr->stop = false;
        opener_intr->go = false;
        size_t p0 = opener_intr->parks;
        opener_thread = std::thread([this] { connman->ThreadOpenConnections({}, {}); });
        std::unique_lock lk(opener_intr->m);
        opener_intr->cv.wait(lk, [&] { return opener_intr->parks > p0; });
    }

    void StopOpener()
    {
        if (!opener_thread.joinable()) return;
        (*opener_intr)();
        opener_thread.join();
    }

    void StepOpener()
    {
        std::unique_lock lk(opener_intr->m);
        size_t p0 = opener_intr->parks;
        opener_intr->go = true;
        opener_intr->cv.notify_all();
        opener_intr->cv.wait(lk, [&] { return opener_intr->parks > p0; });
    }

    std::pair<int, int> CountRestartOutbound() const
    {
        int full = 0;
        int blk = 0;
        LOCK(connman->m_nodes_mutex);
        for (const CNode* n : connman->m_nodes) {
            if (n->fDisconnect) continue;
            if (n->IsFullOutboundConn()) ++full;
            if (n->IsBlockOnlyConn()) ++blk;
        }
        return {full, blk};
    }

    void TeardownNet()
    {
        StopOpener();
        if (setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (peerman && setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        if (connman && peerman) {
            if (mode == "restart") {
                {
                    LOCK(connman->m_nodes_mutex);
                    for (CNode* p : connman->m_nodes) p->fDisconnect = true;
                }
                connman->DisconnectNodes();
            } else {
                for (auto& [_, n] : nodes) {
                    if (n) peerman->FinalizeNode(*n);
                }
                for (CNode* f : fillers) {
                    if (f) peerman->FinalizeNode(*f);
                }
                connman->ClearTestNodes();
            }
        }
        nodes.clear();
        fillers.clear();
        peerman.reset();
        connman.reset();
        opener_intr.reset();
        am.reset();
    }

    void ClockSet(NodeSeconds t)
    {
        now = t;
        SetMockTime(now);
    }

    void ClockAdd(std::chrono::seconds d)
    {
        now += d;
        SetMockTime(now);
    }

    void Deliver(CNode* node, CSerializedNetMsg&& msg)
    {
        connman->FlushSendBuffer(*node);
        (void)connman->ReceiveMsgFrom(*node, std::move(msg));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 16 && !node->fDisconnect; ++i) {
                node->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*node)) break;
            }
        }
        if (setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    void SendOne(CNode* node)
    {
        if (!node) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*node);
        }
        connman->FlushSendBuffer(*node);
    }

    CSerializedNetMsg MakeVersionMsg(int32_t start_height = 0)
    {
        return NetMsg::Make(
            NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(FULL_SERVICES),
            static_cast<int64_t>(TicksSinceEpoch<std::chrono::seconds>(now)),
            int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
            uint64_t{0xaa550000ULL + (++nonce_seq)}, std::string{"/test/"}, start_height, true);
    }

    void Handshake(CNode* node, bool send_cmpct = false)
    {
        SendOne(node);
        Deliver(node, MakeVersionMsg(base_height));
        Deliver(node, NetMsg::Make(NetMsgType::VERACK));
        if (send_cmpct) {
            Deliver(node, NetMsg::Make(NetMsgType::SENDCMPCT, false, CMPCTBLOCKS_VERSION));
        }
    }

    CBlock BuildBlock(const uint256& prev, int height, uint32_t ntime, uint32_t nbits,
                      const std::vector<CTransactionRef>& extra_txs = {})
    {
        const auto& consensus = setup->m_node.chainman->GetConsensus();
        CBlock b;
        b.nVersion = 0x20000000;
        b.hashPrevBlock = prev;
        b.nTime = ntime;
        b.nBits = nbits;
        b.nNonce = 0;

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(height) << static_cast<int64_t>(block_tag++) << OP_0;
        cb.vout.emplace_back(GetBlockSubsidy(height, consensus), spk);

        std::vector<CTransactionRef> vtx;
        vtx.push_back(MakeTransactionRef(cb));
        for (const auto& t : extra_txs) vtx.push_back(t);
        if (!extra_txs.empty()) {
            AddWitnessCommitment(cb, vtx);
            vtx[0] = MakeTransactionRef(cb);
        }
        b.vtx = std::move(vtx);
        b.hashMerkleRoot = BlockMerkleRoot(b);
        while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) {
            ++b.nNonce;
        }
        return b;
    }

    CBlockHeader BuildHeader(const uint256& prev, uint32_t ntime, uint32_t nbits)
    {
        const auto& consensus = setup->m_node.chainman->GetConsensus();
        CBlockHeader h;
        h.nVersion = 0x20000000;
        h.hashPrevBlock = prev;
        h.nTime = ntime;
        h.nBits = nbits;
        h.nNonce = 0;
        uint256 mr;
        uint32_t tag = block_tag++;
        mr.begin()[0] = static_cast<unsigned char>(tag & 0xff);
        mr.begin()[1] = static_cast<unsigned char>((tag >> 8) & 0xff);
        mr.begin()[2] = static_cast<unsigned char>((tag >> 16) & 0xff);
        mr.begin()[3] = static_cast<unsigned char>((tag >> 24) & 0xff);
        h.hashMerkleRoot = mr;
        while (!CheckProofOfWork(h.GetHash(), h.nBits, consensus)) {
            ++h.nNonce;
        }
        return h;
    }

    CTransactionRef MakeSpend(const CTransaction& prev_cb, uint8_t tag)
    {
        CMutableTransaction m;
        m.version = 2;
        m.vin.resize(1);
        m.vin[0].prevout = COutPoint(prev_cb.GetHash(), 0);
        m.vout.emplace_back(49 * COIN, CScript() << static_cast<int64_t>(tag) << OP_DROP << OP_TRUE);
        m.vin[0].scriptSig = CScript() << std::vector<unsigned char>{tag};
        return MakeTransactionRef(std::move(m));
    }

    void InvalidateIfPresent(const uint256& h)
    {
        if (h.IsNull()) return;
        CBlockIndex* idx = nullptr;
        {
            LOCK(cs_main);
            idx = setup->m_node.chainman->m_blockman.LookupBlockIndex(h);
        }
        if (idx && !(idx->nStatus & BLOCK_FAILED_VALID)) {
            BlockValidationState st;
            setup->m_node.chainman->ActiveChainstate().InvalidateBlock(st, idx);
            if (setup->m_node.validation_signals) {
                setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
        }
    }

    std::string NameOfService(const CService& svc) const
    {
        for (const auto& [name, a] : addrs) {
            if (static_cast<const CService&>(a) == svc) return name;
        }
        return "";
    }

    std::string NameOfIp(const CNetAddr& ip) const
    {
        for (const auto& [name, a] : addrs) {
            if (static_cast<const CNetAddr&>(a) == ip) return name;
        }
        return "";
    }

    CNode* FindRestartNode(const std::string& p) const
    {
        LOCK(connman->m_nodes_mutex);
        const CNetAddr ip = static_cast<const CNetAddr&>(addrs.at(p));
        for (CNode* n : connman->m_nodes) {
            if (!n->fDisconnect && static_cast<const CNetAddr&>(n->addr) == ip) return n;
        }
        return nullptr;
    }

    void RemoveHB(const std::string& p)
    {
        hb_order.erase(std::remove(hb_order.begin(), hb_order.end(), p), hb_order.end());
    }

    void AppendHBIfActive(const std::string& p)
    {
        CNode* n = nodes[p];
        if (!n || !n->m_bip152_highbandwidth_to) return;
        for (const auto& x : hb_order) {
            if (x == p) return;
        }
        if (hb_order.size() >= 3) {
            if (n->IsInboundConn()) {
                int out_cnt = 0;
                for (const auto& x : hb_order) {
                    if (nodes[x] && !nodes[x]->IsInboundConn()) ++out_cnt;
                }
                if (out_cnt == 1 && nodes[hb_order.front()] && !nodes[hb_order.front()]->IsInboundConn()) {
                    std::swap(hb_order[0], hb_order[1]);
                }
            }
            hb_order.erase(hb_order.begin());
        }
        hb_order.push_back(p);
    }

    void AddPeerNode(const std::string& p, ConnectionType ct, bool handshake_send_cmpct = false)
    {
        const CAddress& addr = addrs.at(p);
        CNode* n = new CNode{++next_id, nullptr, addr, connman->CalculateKeyedNetGroup(addr), 0, CAddress{}, "", ct, false, 0};
        peerman->InitializeNode(*n, FULL_SERVICES);
        connman->AddTestNode(*n);
        nodes[p] = n;
        Handshake(n, handshake_send_cmpct);
    }

    void Reset()
    {
        TeardownNet();
        EnsureSetup();

        std::error_code ec;
        fs::remove(anchors_path, ec);
        fs::remove(anchors_probe_path, ec);
        restarts = 0;
        restarting = false;
        prot_flag.clear();
        evict_flag.clear();
        pb_flag.clear();
        hb_order.clear();
        sync_peer = "none";
        inb_phase = "idle";
        inb_victim = "none";
        hs_comm = 0;
        hs_buf = 0;
        hs_work = 0;
        hs_phase = "NONE";
        for (const auto& p : peer_names) {
            nodes[p] = nullptr;
            prot_flag[p] = false;
            evict_flag[p] = "none";
            pb_flag[p] = false;
        }

        if (mode == "restart") {
            ClockSet(NodeSeconds{std::chrono::seconds{BASE_TIME}});
            am = std::make_unique<AddrMan>(ngm, true, 0);
            CAddress h1 = addrs["h1"];
            h1.nTime = now;
            am->Add({h1}, srcs["h1"]);
            am->Good(h1, now - 5h);

            opener_intr = std::make_shared<StepInterrupt>();
            connman = std::make_unique<EclipseConnman>(0x1337, 0x1337, *am, ngm, Params(), true, opener_intr);
            CConnman::Options copts;
            copts.m_local_services = FULL_SERVICES;
            copts.m_max_automatic_connections = 16;
            connman->Init(copts);
            connman->semOutbound = std::make_unique<std::counting_semaphore<>>(16);
            connman->fAddressesInitialized = true;
            connman->SetPeerConnectTimeout(std::chrono::hours{10000});

            PeerManager::Options popts;
            popts.deterministic_rng = true;
            peerman = PeerManager::make(*connman, *am, nullptr, *setup->m_node.chainman, *setup->m_node.mempool, *setup->m_node.warnings, popts);
            connman->SetMsgProc(peerman.get());
            setup->m_node.validation_signals->RegisterValidationInterface(peerman.get());

            CountingSemaphoreGrant<> grant(*connman->semOutbound, true);
            connman->OpenNetworkConnection(addrs["h1"], false, std::move(grant), nullptr, ConnectionType::BLOCK_RELAY, false, std::nullopt);
            StartOpener();
            ClearLogs();
            return;
        }

        if (mode == "rotation") {
            InvalidateIfPresent(hashBlk1);
            hashBlk1.SetNull();

            uint32_t base_time = 0;
            uint32_t nbits = 0;
            {
                LOCK(cs_main);
                base_tip = setup->m_node.chainman->ActiveChain().Tip();
                base_hash = base_tip->GetBlockHash();
                base_height = base_tip->nHeight;
                base_time = std::max<uint32_t>(base_tip->GetMedianTimePast(), base_tip->GetBlockTime());
                nbits = base_tip->nBits;
            }
            blk1 = BuildBlock(base_hash, base_height + 1, base_time + 1, nbits);
            hashBlk1 = blk1.GetHash();

            t0 = NodeSeconds{std::chrono::seconds{static_cast<int64_t>(base_time) + 25 * 600}};
            ClockSet(t0);
            last_tip_reset = t0;
            if (setup->m_node.chainman->IsInitialBlockDownload()) {
                static_cast<TestChainstateManager&>(*setup->m_node.chainman).JumpOutOfIbd();
            }

            am = std::make_unique<AddrMan>(ngm, true, 0);
            connman = std::make_unique<EclipseConnman>(0x1337, 0x1337, *am, ngm, Params());
            CConnman::Options copts;
            copts.m_use_addrman_outgoing = true;
            copts.m_peer_connect_timeout = 86400;
            connman->Init(copts);
            connman->m_max_outbound_full_relay = 5;
            connman->m_max_outbound_block_relay = 1;
            connman->SetPeerConnectTimeout(86400s);

            PeerManager::Options popts;
            popts.deterministic_rng = true;
            peerman = PeerManager::make(*connman, *am, nullptr, *setup->m_node.chainman, *setup->m_node.mempool, *setup->m_node.warnings, popts);
            connman->SetMsgProc(peerman.get());
            setup->m_node.validation_signals->RegisterValidationInterface(peerman.get());

            std::vector<CBlock> tip_hdrs;
            tip_hdrs.emplace_back(base_tip->GetBlockHeader());
            for (int i = 0; i < 3; ++i) {
                CAddress fa = MakeAddrV6(static_cast<uint8_t>(0x90 + i), 1);
                CNode* fn = new CNode{++next_id, nullptr, fa, connman->CalculateKeyedNetGroup(fa), 0, CAddress{}, "", ConnectionType::OUTBOUND_FULL_RELAY, false, 0};
                peerman->InitializeNode(*fn, FULL_SERVICES);
                connman->AddTestNode(*fn);
                fillers.push_back(fn);
                Handshake(fn);
                Deliver(fn, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(tip_hdrs)));
            }

            AddPeerNode("a1", ConnectionType::OUTBOUND_FULL_RELAY);
            AddPeerNode("a2", ConnectionType::OUTBOUND_FULL_RELAY);
            AddPeerNode("a3", ConnectionType::BLOCK_RELAY);
            SendOne(nodes["a1"]);
            SendOne(nodes["a2"]);
            SendOne(nodes["a3"]);
            peerman->CheckForStaleTipAndEvictPeers();
            ClearLogs();
            return;
        }

        InvalidateIfPresent(hashAdv1);
        InvalidateIfPresent(hashBlk1a);
        hashAdv1.SetNull();
        hashBlk1a.SetNull();
        hashBlk1b.SetNull();
        hashBlk1c.SetNull();
        hashBlk2.SetNull();

        uint32_t base_time = 0;
        uint32_t nbits = 0;
        arith_uint256 base_work;
        {
            LOCK(cs_main);
            base_tip = setup->m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            base_height = base_tip->nHeight;
            base_time = std::max<uint32_t>(base_tip->GetMedianTimePast(), base_tip->GetBlockTime());
            nbits = base_tip->nBits;
            base_work = base_tip->nChainWork;
        }
        const_cast<std::optional<arith_uint256>&>(setup->m_node.chainman->m_options.minimum_chain_work) = base_work + arith_uint256{4};
        static_cast<TestChainstateManager&>(*setup->m_node.chainman).ResetIbd();

        t0 = NodeSeconds{std::chrono::seconds{static_cast<int64_t>(base_time) + 48 * 3600}};
        ClockSet(t0);

        uint32_t recent = static_cast<uint32_t>(TicksSinceEpoch<std::chrono::seconds>(t0)) - 1200;
        uint32_t exit_ibd_time = static_cast<uint32_t>(TicksSinceEpoch<std::chrono::seconds>(t0)) - 15000;
        advHdr1 = BuildHeader(base_hash, base_time + 1, nbits);
        hashAdv1 = advHdr1.GetHash();
        blk1a = BuildBlock(base_hash, base_height + 1, base_time + 1, nbits);
        hashBlk1a = blk1a.GetHash();
        blk1b = BuildBlock(hashBlk1a, base_height + 2, exit_ibd_time, nbits);
        hashBlk1b = blk1b.GetHash();
        blk1c = BuildBlock(hashBlk1b, base_height + 3, recent, nbits);
        hashBlk1c = blk1c.GetHash();

        tx1 = MakeTransactionRef(chain_setup->CreateValidMempoolTransaction(
            chain_setup->m_coinbase_txns[0], 0, 0, chain_setup->coinbaseKey,
            CScript() << int64_t{1} << OP_DROP << OP_TRUE, 49 * COIN, false));
        tx_wrong = MakeTransactionRef(chain_setup->CreateValidMempoolTransaction(
            chain_setup->m_coinbase_txns[1], 0, 0, chain_setup->coinbaseKey,
            CScript() << int64_t{2} << OP_DROP << OP_TRUE, 49 * COIN, false));
        blk2 = BuildBlock(hashBlk1c, base_height + 4, recent + 10, nbits, {tx1});
        hashBlk2 = blk2.GetHash();

        am = std::make_unique<AddrMan>(ngm, true, 0);
        connman = std::make_unique<EclipseConnman>(0x1337, 0x1337, *am, ngm, Params());
        CConnman::Options copts;
        copts.m_use_addrman_outgoing = true;
        copts.m_peer_connect_timeout = 86400;
        connman->Init(copts);
        connman->SetPeerConnectTimeout(86400s);

        PeerManager::Options popts;
        popts.deterministic_rng = true;
        popts.max_headers_result = 1;
        peerman = PeerManager::make(*connman, *am, nullptr, *setup->m_node.chainman, *setup->m_node.mempool, *setup->m_node.warnings, popts);
        connman->SetMsgProc(peerman.get());
        setup->m_node.validation_signals->RegisterValidationInterface(peerman.get());

        AddPeerNode("h1", ConnectionType::OUTBOUND_FULL_RELAY, true);
        AddPeerNode("a1", ConnectionType::BLOCK_RELAY, true);
        AddPeerNode("a2", ConnectionType::INBOUND, true);
        ClearLogs();
    }

    void UpdateRotationLogs()
    {
        for (const auto& p : peer_names) {
            CNode* n = nodes[p];
            if (!n) continue;
            if (LogHasFor("Protecting outbound peer=", n)) prot_flag[p] = true;
            if (n->fDisconnect && evict_flag[p] == "none") {
                if (LogHasFor("disconnecting extra outbound peer=", n)) evict_flag[p] = "extra";
                else if (LogHasFor("disconnecting extra block-relay-only peer=", n)) evict_flag[p] = "extrablock";
                else if (LogHasFor("Outbound peer has old chain", n)) evict_flag[p] = "chainsync";
                else evict_flag[p] = "other";
            }
        }
    }

    std::optional<CAddress> SelectFromAddrMan(const std::string& arg, bool new_only,
                                              const std::unordered_set<Network>& networks)
    {
        const CService target = static_cast<CService>(addrs.at(arg));
        for (int i = 0; i < 8192; ++i) {
            auto [cand, _last_try] = am->Select(new_only, networks);
            if (!cand.IsValid()) break;
            if (static_cast<CService>(cand) == target) return cand;
        }
        return std::nullopt;
    }

    bool ApplyRestart(const std::string& op, const std::string& arg)
    {
        if (op == "AdvAddrFlood") {
            CAddress a = addrs.at(arg);
            a.nTime = now;
            am->Add({a}, srcs.at(arg));
            return true;
        }
        if (op == "FeelerGood" || op == "FeelerCollide") {
            (void)am->SelectTriedCollision();
            auto sel = SelectFromAddrMan(arg, true, {addrs.at(arg).GetNetwork()});
            if (sel) {
                am->Good(*sel, now);
            }
            return true;
        }
        if (op == "ResolveTriedCollision") {
            auto [old_addr, _last_try] = am->SelectTriedCollision();
            if (old_addr.IsValid()) {
                am->Good(old_addr, now);
                am->ResolveCollisions();
            }
            return true;
        }
        if (op == "OpenAnchor") {
            std::vector<CAddress> others;
            bool found = false;
            {
                LOCK(connman->m_anchors_mutex);
                for (const auto& a : connman->m_anchors) {
                    if (!found && static_cast<CService>(a) == static_cast<CService>(addrs.at(arg))) {
                        found = true;
                    } else {
                        others.push_back(a);
                    }
                }
                connman->m_anchors.clear();
                if (found) connman->m_anchors.push_back(addrs.at(arg));
            }
            if (found) {
                auto [cur_full, cur_blk] = CountRestartOutbound();
                connman->m_max_outbound_full_relay = cur_full;
                connman->m_max_outbound_block_relay = cur_blk + 1;
                g_select_target.reset();
                g_select_filter_active = true;
                StepOpener();
                g_select_filter_active = false;
            }
            {
                LOCK(connman->m_anchors_mutex);
                connman->m_anchors = std::move(others);
            }
            return true;
        }
        if (op == "OpenFull") {
            auto [cur_full, cur_blk] = CountRestartOutbound();
            connman->m_max_outbound_full_relay = cur_full + 1;
            connman->m_max_outbound_block_relay = cur_blk;
            g_select_target = static_cast<CService>(addrs.at(arg));
            g_select_filter_active = true;
            StepOpener();
            g_select_filter_active = false;
            g_select_target.reset();
            return true;
        }
        if (op == "OpenBlockRelay") {
            auto [cur_full, cur_blk] = CountRestartOutbound();
            connman->m_max_outbound_full_relay = cur_full;
            connman->m_max_outbound_block_relay = cur_blk + 1;
            g_select_target = static_cast<CService>(addrs.at(arg));
            g_select_filter_active = true;
            StepOpener();
            g_select_filter_active = false;
            g_select_target.reset();
            return true;
        }
        if (op == "DropFullPeer") {
            if (CNode* n = FindRestartNode(arg)) {
                n->fDisconnect = true;
                connman->DisconnectNodes();
            }
            return true;
        }
        if (op == "ShutdownSaveAnchors") {
            std::vector<CAddress> to_save = connman->GetCurrentBlockRelayOnlyConns();
            DumpAnchors(anchors_path, to_save);
            {
                LOCK(connman->m_nodes_mutex);
                for (CNode* n : connman->m_nodes) n->fDisconnect = true;
            }
            connman->DisconnectNodes();
            {
                LOCK(connman->m_anchors_mutex);
                connman->m_anchors.clear();
            }
            restarting = true;
            ++restarts;
            return true;
        }
        if (op == "RestartLoadAnchors") {
            auto loaded = ReadAnchors(anchors_path);
            {
                LOCK(connman->m_anchors_mutex);
                connman->m_anchors = std::move(loaded);
            }
            restarting = false;
            return true;
        }
        return false;
    }

    bool ApplyRotation(const std::string& op, const std::string& arg)
    {
        if (op == "RotAnnounceTip") {
            CNode* n = nodes[arg];
            std::vector<CBlock> hdrs;
            {
                LOCK(cs_main);
                hdrs.emplace_back(setup->m_node.chainman->ActiveChain().Tip()->GetBlockHeader());
            }
            Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotAnnounceNext") {
            CNode* n = nodes[arg];
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(static_cast<const CBlockHeader&>(blk1));
            Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotRequestBlock") {
            SendOne(nodes[arg]);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotDeliverHonestBlock") {
            CNode* n = nodes[arg];
            Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blk1)));
            last_tip_reset = now;
            AppendHBIfActive(arg);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotHbDeliver") {
            CNode* n = nodes[arg];
            CBlockHeaderAndShortTxIDs cmpct{blk1, CMPCT_NONCE};
            Deliver(n, NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
            last_tip_reset = now;
            AppendHBIfActive(arg);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotArmStall") {
            return true;
        }
        if (op == "RotStallDisconnect") {
            NodeSeconds saved = now;
            ClockAdd(700s);
            SendOne(nodes[arg]);
            ClockSet(saved);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotMarkStale") {
            return true;
        }
        if (op == "RotCheckStaleTip") {
            ClockAdd(1900s);
            peerman->CheckForStaleTipAndEvictPeers();
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotOpenFullRegular" || op == "RotOpenFullExtra") {
            AddPeerNode(arg, ConnectionType::OUTBOUND_FULL_RELAY, arg == "h1");
            SendOne(nodes[arg]);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotOpenBlock") {
            AddPeerNode(arg, ConnectionType::BLOCK_RELAY, arg == "h1");
            SendOne(nodes[arg]);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotEvictExtraFull" || op == "RotEvictExtraBlock") {
            ClockAdd(35s);
            peerman->CheckForStaleTipAndEvictPeers();
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotChainSyncEvict") {
            NodeSeconds saved = now;
            CNode* n = nodes[arg];
            SendOne(n);
            ClockAdd(1205s);
            SendOne(n);
            ClockAdd(125s);
            SendOne(n);
            ClockSet(saved);
            UpdateRotationLogs();
            return true;
        }
        if (op == "RotFinalizeDisconnect") {
            CNode* n = nodes[arg];
            if (n) {
                peerman->FinalizeNode(*n);
                connman->RemoveTestNode(*n);
                delete n;
                nodes[arg] = nullptr;
            }
            prot_flag[arg] = false;
            evict_flag[arg] = "none";
            RemoveHB(arg);
            return true;
        }
        return false;
    }

    bool ApplyHbStall(const std::string& op, const std::string& arg)
    {
        if (op == "HbStartHeadersSync") {
            CNode* n = nodes[arg];
            SendOne(n);
            if (LogHasFor("initial getheaders (", n)) {
                sync_peer = arg;
            }
            return true;
        }
        if (op == "HbAdvLowWorkHeaders") {
            CNode* n = nodes[arg];
            std::vector<CBlock> hdrs;
            hdrs.emplace_back(advHdr1);
            Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(n->GetId(), st) && st.presync_height >= 0) {
                hs_phase = "PRE";
                hs_work = 1;
                hs_comm = 1;
            } else {
                hs_phase = "NONE";
                hs_work = 0;
                hs_comm = 0;
            }
            return true;
        }
        if (op == "HbArmHdrTimeout") {
            return true;
        }
        if (op == "HbTimeoutHeadersSync") {
            CNode* n = nodes[sync_peer];
            ClockAdd(1000s);
            SendOne(n);
            if (n && n->fDisconnect) {
                peerman->FinalizeNode(*n);
                connman->RemoveTestNode(*n);
                delete n;
                nodes[sync_peer] = nullptr;
                pb_flag[sync_peer] = false;
                RemoveHB(sync_peer);
                sync_peer = "none";
                hs_phase = "NONE";
                hs_work = 0;
                hs_comm = 0;
                hs_buf = 0;
            }
            return true;
        }
        if (op == "HbHonestPreSync") {
            CNode* n = nodes[arg];
            for (const CBlock* b : {&blk1a, &blk1b}) {
                std::vector<CBlock> hdrs;
                hdrs.emplace_back(static_cast<const CBlockHeader&>(*b));
                Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            }
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(n->GetId(), st) && st.presync_height >= base_height + 2) {
                hs_phase = "RE";
                hs_work = 2;
                hs_comm = 1;
                hs_buf = 1;
            }
            return true;
        }
        if (op == "HbHonestRedownload") {
            CNode* n = nodes[arg];
            for (const CBlock* b : {&blk1a, &blk1b, &blk1c}) {
                std::vector<CBlock> hdrs;
                hdrs.emplace_back(static_cast<const CBlockHeader&>(*b));
                Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            }
            std::vector<CBlock> empty_hdrs;
            Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(empty_hdrs)));
            sync_peer = "none";
            hs_phase = "NONE";
            hs_work = 0;
            hs_comm = 0;
            hs_buf = 0;
            return true;
        }
        if (op == "HbRequestFullBlock") {
            SendOne(nodes[arg]);
            return true;
        }
        if (op == "HbAdvDeliverBlock") {
            CNode* n = nodes[arg];
            for (const CBlock* b : {&blk1a, &blk1b, &blk1c}) {
                std::vector<CBlock> hdrs;
                hdrs.emplace_back(static_cast<const CBlockHeader&>(*b));
                Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
            }
            SendOne(n);
            for (const CBlock* b : {&blk1a, &blk1b}) {
                Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(*b)));
            }
            std::vector<CBlock> h2;
            h2.emplace_back(static_cast<const CBlockHeader&>(blk2));
            Deliver(nodes["h1"], NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(h2)));
            Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blk1c)));
            AppendHBIfActive(arg);
            return true;
        }
        if (op == "HbHonestDeliverBlock") {
            CNode* n = nodes[arg];
            int cur_tip = ObserveTip();
            if (cur_tip == 0) {
                for (const CBlock* b : {&blk1a, &blk1b}) {
                    Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(*b)));
                }
                std::vector<CBlock> h2;
                h2.emplace_back(static_cast<const CBlockHeader&>(blk2));
                Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(h2)));
                Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blk1c)));
                AppendHBIfActive(arg);
            } else {
                if (pb_flag[arg]) {
                    BlockTransactions bt;
                    bt.blockhash = hashBlk2;
                    bt.txn = {tx1};
                    Deliver(n, NetMsg::Make(NetMsgType::BLOCKTXN, TX_WITH_WITNESS(bt)));
                } else {
                    Deliver(n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blk2)));
                }
                for (const auto& p : peer_names) pb_flag[p] = false;
                AppendHBIfActive(arg);
            }
            return true;
        }
        if (op == "HbAdvCmpctWithhold" || op == "HbHonestCmpct") {
            CNode* n = nodes[arg];
            CBlockHeaderAndShortTxIDs cmpct{blk2, CMPCT_NONCE};
            Deliver(n, NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(n->GetId(), st)) {
                for (int h : st.vHeightInFlight) {
                    if (h == base_height + 4) pb_flag[arg] = true;
                }
            }
            return true;
        }
        if (op == "HbCmpctFailFallback") {
            CNode* n = nodes[arg];
            BlockTransactions bt;
            bt.blockhash = hashBlk2;
            bt.txn = {tx_wrong};
            Deliver(n, NetMsg::Make(NetMsgType::BLOCKTXN, TX_WITH_WITNESS(bt)));
            pb_flag[arg] = false;
            return true;
        }
        if (op == "HbArmStall") {
            return true;
        }
        if (op == "HbStallDisconnect") {
            NodeSeconds saved = now;
            CNode* n = nodes[arg];
            ClockAdd(1500s);
            SendOne(n);
            ClockSet(saved);
            if (n && n->fDisconnect) {
                peerman->FinalizeNode(*n);
                connman->RemoveTestNode(*n);
                delete n;
                nodes[arg] = nullptr;
                pb_flag[arg] = false;
                RemoveHB(arg);
            }
            return true;
        }
        if (op == "HbAdvConnectInb") {
            AddPeerNode(arg, ConnectionType::INBOUND, true);
            return true;
        }
        if (op == "HbStartInbEvict") {
            inb_phase = "start";
            inb_victim = "none";
            return true;
        }
        if (op == "HbPickInbEvict") {
            std::vector<NodeEvictionCandidate> cands;
            NodeId target_id = nodes[arg] ? nodes[arg]->GetId() : -1;
            NodeId fid = 10000;
            for (int i = 0; i < 4; ++i) {
                cands.push_back(NodeEvictionCandidate{
                    .id = ++fid, .m_connected = NodeSeconds{100s}, .m_min_ping_time = 10s,
                    .m_last_block_time = 0s, .m_last_tx_time = 0s, .fRelevantServices = false, .m_relay_txs = true,
                    .fBloomFilter = false, .nKeyedNetGroup = 0xffffffffffffff00ULL + static_cast<uint64_t>(i),
                    .prefer_evict = false, .m_is_local = false, .m_network = NET_IPV4, .m_noban = false,
                    .m_conn_type = ConnectionType::INBOUND});
            }
            for (int i = 0; i < 8; ++i) {
                cands.push_back(NodeEvictionCandidate{
                    .id = ++fid, .m_connected = NodeSeconds{100s}, .m_min_ping_time = 1us,
                    .m_last_block_time = 0s, .m_last_tx_time = 0s, .fRelevantServices = false, .m_relay_txs = true,
                    .fBloomFilter = false, .nKeyedNetGroup = static_cast<uint64_t>(i + 1),
                    .prefer_evict = false, .m_is_local = false, .m_network = NET_IPV4, .m_noban = false,
                    .m_conn_type = ConnectionType::INBOUND});
            }
            for (int i = 0; i < 4; ++i) {
                cands.push_back(NodeEvictionCandidate{
                    .id = ++fid, .m_connected = NodeSeconds{100s}, .m_min_ping_time = 10s,
                    .m_last_block_time = 0s, .m_last_tx_time = 1000s, .fRelevantServices = false, .m_relay_txs = true,
                    .fBloomFilter = false, .nKeyedNetGroup = static_cast<uint64_t>(i + 20),
                    .prefer_evict = false, .m_is_local = false, .m_network = NET_IPV4, .m_noban = false,
                    .m_conn_type = ConnectionType::INBOUND});
            }
            for (int i = 0; i < 4; ++i) {
                cands.push_back(NodeEvictionCandidate{
                    .id = ++fid, .m_connected = NodeSeconds{100s}, .m_min_ping_time = 10s,
                    .m_last_block_time = 1000s, .m_last_tx_time = 0s, .fRelevantServices = false, .m_relay_txs = true,
                    .fBloomFilter = false, .nKeyedNetGroup = static_cast<uint64_t>(i + 30),
                    .prefer_evict = false, .m_is_local = false, .m_network = NET_IPV4, .m_noban = false,
                    .m_conn_type = ConnectionType::INBOUND});
            }
            for (const auto& p : peer_names) {
                CNode* n = nodes[p];
                if (!n || !n->IsInboundConn()) continue;
                cands.push_back(NodeEvictionCandidate{
                    .id = n->GetId(),
                    .m_connected = (n->GetId() == target_id) ? NodeSeconds{1000s} : NodeSeconds{200s},
                    .m_min_ping_time = 10s,
                    .m_last_block_time = 0s, .m_last_tx_time = 0s, .fRelevantServices = true, .m_relay_txs = true,
                    .fBloomFilter = false, .nKeyedNetGroup = 100, .prefer_evict = (n->GetId() == target_id),
                    .m_is_local = false, .m_network = NET_IPV4, .m_noban = false, .m_conn_type = ConnectionType::INBOUND});
            }
            std::optional<NodeId> ev = SelectNodeToEvict(std::move(cands));
            inb_phase = "done";
            inb_victim = "none";
            if (ev) {
                for (const auto& p : peer_names) {
                    if (nodes[p] && nodes[p]->GetId() == *ev) inb_victim = p;
                }
            }
            return true;
        }
        if (op == "HbApplyInbEvict") {
            if (inb_victim != "none") {
                CNode* n = nodes[inb_victim];
                if (n) {
                    peerman->FinalizeNode(*n);
                    connman->RemoveTestNode(*n);
                    delete n;
                    nodes[inb_victim] = nullptr;
                }
                pb_flag[inb_victim] = false;
                RemoveHB(inb_victim);
            }
            inb_phase = "idle";
            inb_victim = "none";
            return true;
        }
        return false;
    }

    bool ApplyAction(const std::string& op, const std::string& arg)
    {
        ClearLogs();
        if (mode == "restart") return ApplyRestart(op, arg);
        if (mode == "rotation") return ApplyRotation(op, arg);
        return ApplyHbStall(op, arg);
    }

    int ObserveTip() const
    {
        LOCK(cs_main);
        const CBlockIndex* t = setup->m_node.chainman->ActiveChain().Tip();
        if (!t) return 0;
        if (mode == "rotation") {
            return (!hashBlk1.IsNull() && t->GetBlockHash() == hashBlk1) ? 1 : 0;
        }
        if (!hashBlk2.IsNull() && t->GetBlockHash() == hashBlk2) return 2;
        if (!hashBlk1c.IsNull() && t->GetBlockHash() == hashBlk1c) return 1;
        return 0;
    }

    int ObserveBestHdr() const
    {
        LOCK(cs_main);
        const CBlockIndex* bh = setup->m_node.chainman->m_best_header;
        if (!bh) return 0;
        if (mode == "rotation") {
            return (!hashBlk1.IsNull() && bh->GetBlockHash() == hashBlk1) ? 1 : 0;
        }
        if (!hashBlk2.IsNull() && bh->GetBlockHash() == hashBlk2) return 2;
        if (!hashBlk1c.IsNull() && bh->GetBlockHash() == hashBlk1c) return 2;
        if (!hashAdv1.IsNull() && bh->GetBlockHash() == hashAdv1) return 1;
        return 0;
    }

    Observed Observe() const
    {
        Observed o;
        for (const auto& p : peer_names) {
            o.conn[p] = "none";
            o.peer_sync_h[p] = -1;
            o.prot[p] = false;
            o.last_ann[p] = 0;
            o.last_blk[p] = 0;
            o.evict_cause[p] = "none";
        }
        if (mode == "restart") {
            {
                LOCK(connman->m_nodes_mutex);
                for (const CNode* n : connman->m_nodes) {
                    if (n->fDisconnect) continue;
                    std::string p = NameOfIp(static_cast<const CNetAddr&>(n->addr));
                    if (p.empty()) continue;
                    if (n->m_conn_type == ConnectionType::BLOCK_RELAY) o.conn[p] = "block";
                    else if (n->m_conn_type == ConnectionType::OUTBOUND_FULL_RELAY) o.conn[p] = "full";
                }
            }
            for (const auto& [ai, pos] : am->GetEntries(false)) {
                std::string p = NameOfService(static_cast<const CService&>(ai));
                if (!p.empty()) o.am_new.insert(p);
            }
            for (const auto& [ai, pos] : am->GetEntries(true)) {
                std::string p = NameOfService(static_cast<const CService&>(ai));
                if (!p.empty()) o.am_tried.insert(p);
            }
            {
                LOCK(am->m_impl->cs);
                for (auto nid : am->m_impl->m_tried_collisions) {
                    auto it = am->m_impl->mapInfo.find(nid);
                    if (it != am->m_impl->mapInfo.end()) {
                        std::string p = NameOfService(static_cast<const CService&>(it->second));
                        if (!p.empty()) o.am_coll.insert(p);
                    }
                }
            }
            if (restarting) {
                std::error_code ec;
                if (std::filesystem::exists(anchors_path, ec)) {
                    std::filesystem::copy_file(anchors_path, anchors_probe_path,
                                               std::filesystem::copy_options::overwrite_existing, ec);
                    for (const auto& a : ReadAnchors(anchors_probe_path)) {
                        std::string p = NameOfService(static_cast<const CService&>(a));
                        if (!p.empty()) o.anchors.insert(p);
                    }
                }
            } else {
                LOCK(connman->m_anchors_mutex);
                for (const auto& a : connman->m_anchors) {
                    std::string p = NameOfService(static_cast<const CService&>(a));
                    if (!p.empty()) o.anchors.insert(p);
                }
            }
            o.restarts = restarts;
            o.restarting = restarting;
            return o;
        }

        if (mode == "rotation") {
            o.tip = ObserveTip();
            o.best_hdr = ObserveBestHdr();
            o.try_extra = connman->GetTryNewOutboundPeer();
            o.in_flight[1] = {};
            o.hb_peers = hb_order;
            for (const auto& p : peer_names) {
                CNode* n = nodes.at(p);
                if (!n) continue;
                o.conn[p] = (n->m_conn_type == ConnectionType::BLOCK_RELAY) ? "block" : "full";
                o.prot[p] = prot_flag.at(p);
                o.evict_cause[p] = evict_flag.at(p);
                if (n->m_last_block_time.load() > 0s) {
                    o.last_blk[p] = 1;
                }
                CNodeStateStats st;
                if (peerman->GetNodeStateStats(n->GetId(), st)) {
                    if (st.nSyncHeight >= base_height) o.peer_sync_h[p] = st.nSyncHeight - base_height;
                    for (int h : st.vHeightInFlight) {
                        if (h == base_height + 1) o.in_flight[1].insert(p);
                    }
                    if (st.m_last_block_announcement > NodeClock::epoch) {
                        o.last_ann[p] = 1;
                    }
                }
            }
            return o;
        }

        o.tip = ObserveTip();
        o.best_hdr = ObserveBestHdr();
        o.in_flight[1] = {};
        o.in_flight[2] = {};
        o.sync_peer = sync_peer;
        o.hs_phase = hs_phase;
        o.hs_work = hs_work;
        o.hs_comm = hs_comm;
        o.hs_buf = hs_buf;
        o.hb_peers = hb_order;
        o.inb_phase = inb_phase;
        o.inb_victim = inb_victim;
        for (const auto& p : peer_names) {
            CNode* n = nodes.at(p);
            if (!n) continue;
            if (n->m_conn_type == ConnectionType::OUTBOUND_FULL_RELAY) o.conn[p] = "full";
            else if (n->m_conn_type == ConnectionType::BLOCK_RELAY) o.conn[p] = "block";
            else if (n->m_conn_type == ConnectionType::INBOUND) o.conn[p] = "inb";
            if (pb_flag.at(p)) o.pb_peers.insert(p);
            CNodeStateStats st;
            if (peerman->GetNodeStateStats(n->GetId(), st)) {
                if (st.nSyncHeight >= base_height + 3) o.peer_sync_h[p] = 2;
                else if (st.nSyncHeight == base_height + 1) o.peer_sync_h[p] = 1;
                for (int h : st.vHeightInFlight) {
                    if (h >= base_height + 1 && h <= base_height + 3) o.in_flight[1].insert(p);
                    else if (h == base_height + 4) o.in_flight[2].insert(p);
                }
            }
        }
        return o;
    }
};

struct VarIdx {
    int act{-1};
    int conn{-1}, amNew{-1}, amTried{-1}, amColl{-1}, anchors{-1}, restarts{-1}, restarting{-1};
    int tip{-1}, bestHdr{-1}, peerSyncH{-1}, inFlight{-1};
    int prot{-1}, tryExtra{-1}, lastAnn{-1}, lastBlk{-1}, evictCause{-1};
    int hbPeers{-1}, pbPeers{-1}, syncPeer{-1}, hsPhase{-1}, hsWork{-1}, hsComm{-1}, hsBuf{-1};
    int inbPhase{-1}, inbVictim{-1};
};

EclipseHarness* g_core = nullptr;
VarIdx g_v;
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
    tlac_common::global_tmp().ensure("eclipse_tlac");
    if (!g_core) g_core = new EclipseHarness();
}

void on_exit_cleanup()
{
    cleanup_core();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    tlac_common::init_model();
    g_v.act = tlac_common::var_index("act");
    g_v.conn = tlac_common::var_index("conn");
    g_v.amNew = tlac_common::var_index("amNew");
    g_v.amTried = tlac_common::var_index("amTried");
    g_v.amColl = tlac_common::var_index("amColl");
    g_v.anchors = tlac_common::var_index("anchors");
    g_v.restarts = tlac_common::var_index("restarts");
    g_v.restarting = tlac_common::var_index("restarting");
    g_v.tip = tlac_common::var_index("tip");
    g_v.bestHdr = tlac_common::var_index("bestHdr");
    g_v.peerSyncH = tlac_common::var_index("peerSyncH");
    g_v.inFlight = tlac_common::var_index("inFlight");
    g_v.prot = tlac_common::var_index("prot");
    g_v.tryExtra = tlac_common::var_index("tryExtra");
    g_v.lastAnn = tlac_common::var_index("lastAnn");
    g_v.lastBlk = tlac_common::var_index("lastBlk");
    g_v.evictCause = tlac_common::var_index("evictCause");
    g_v.hbPeers = tlac_common::var_index("hbPeers");
    g_v.pbPeers = tlac_common::var_index("pbPeers");
    g_v.syncPeer = tlac_common::var_index("syncPeer");
    g_v.hsPhase = tlac_common::var_index("hsPhase");
    g_v.hsWork = tlac_common::var_index("hsWork");
    g_v.hsComm = tlac_common::var_index("hsComm");
    g_v.hsBuf = tlac_common::var_index("hsBuf");
    g_v.inbPhase = tlac_common::var_index("inbPhase");
    g_v.inbVictim = tlac_common::var_index("inbVictim");
}

bool check_refinement(const Observed& c, size_t step, const std::string& label, bool abort_on_mismatch)
{
    std::array<tlac_v, 48> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    auto m_conn = tlac_common::to_str_str_map(vs[g_v.conn]);
    if (m_conn != c.conn) {
        return tlac_common::mismatch(abort_on_mismatch, "eclipse[%s] step %zu (%s): conn mismatch",
                                     g_core->mode.c_str(), step, label.c_str());
    }

    if (g_core->mode == "restart") {
        auto m_new = tlac_common::to_str_set(vs[g_v.amNew]);
        auto m_tried = tlac_common::to_str_set(vs[g_v.amTried]);
        auto m_coll = tlac_common::to_str_set(vs[g_v.amColl]);
        auto m_anc = tlac_common::to_str_set(vs[g_v.anchors]);
        int m_rst = tlac_common::as_i32(vs[g_v.restarts]);
        bool m_rstg = tlac_common::as_bool(vs[g_v.restarting]);
        if (m_new != c.am_new || m_tried != c.am_tried || m_coll != c.am_coll ||
            m_anc != c.anchors || m_rst != c.restarts || m_rstg != c.restarting) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "eclipse[restart] step %zu (%s): state mismatch new=%zu/%zu tried=%zu/%zu coll=%zu/%zu anc=%zu/%zu rst=%d/%d rstg=%d/%d",
                step, label.c_str(),
                m_new.size(), c.am_new.size(), m_tried.size(), c.am_tried.size(),
                m_coll.size(), c.am_coll.size(), m_anc.size(), c.anchors.size(),
                m_rst, c.restarts, (int)m_rstg, (int)c.restarting);
        }
        return true;
    }

    if (g_core->mode == "rotation") {
        int m_tip = tlac_common::as_i32(vs[g_v.tip]);
        int m_bh = tlac_common::as_i32(vs[g_v.bestHdr]);
        bool m_te = tlac_common::as_bool(vs[g_v.tryExtra]);
        auto m_sh_raw = tlac_common::to_str_int_map(vs[g_v.peerSyncH]);
        std::map<std::string, int> m_sh;
        for (const auto& [k, v] : m_sh_raw) m_sh[k] = static_cast<int>(v);
        auto m_prot = tlac_common::to_str_bool_map(vs[g_v.prot]);
        auto m_la_raw = tlac_common::to_str_int_map(vs[g_v.lastAnn]);
        std::map<std::string, int> m_la;
        for (const auto& [k, v] : m_la_raw) m_la[k] = static_cast<int>(v);
        auto m_lb_raw = tlac_common::to_str_int_map(vs[g_v.lastBlk]);
        std::map<std::string, int> m_lb;
        for (const auto& [k, v] : m_lb_raw) m_lb[k] = static_cast<int>(v);
        auto m_hb = tlac_common::to_str_vec(vs[g_v.hbPeers]);
        auto m_ev = tlac_common::to_str_str_map(vs[g_v.evictCause]);
        auto m_if1 = tlac_common::to_str_set(tlac_common::fcn_get_int(vs[g_v.inFlight], 1));

        if (m_tip != c.tip || m_bh != c.best_hdr || m_te != c.try_extra ||
            m_sh != c.peer_sync_h || m_prot != c.prot || m_la != c.last_ann ||
            m_lb != c.last_blk || m_hb != c.hb_peers ||
            m_ev != c.evict_cause || m_if1 != c.in_flight.at(1)) {
            return tlac_common::mismatch(
                abort_on_mismatch,
                "eclipse[rotation] step %zu (%s): mismatch tip=%d/%d bh=%d/%d te=%d/%d if1=%zu/%zu sh=%d prot=%d la=%d lb=%d hb=%zu/%zu ev=%d",
                step, label.c_str(), m_tip, c.tip, m_bh, c.best_hdr, (int)m_te, (int)c.try_extra,
                m_if1.size(), c.in_flight.at(1).size(),
                (int)(m_sh == c.peer_sync_h), (int)(m_prot == c.prot),
                (int)(m_la == c.last_ann), (int)(m_lb == c.last_blk),
                m_hb.size(), c.hb_peers.size(), (int)(m_ev == c.evict_cause));
        }
        return true;
    }

    int m_tip = tlac_common::as_i32(vs[g_v.tip]);
    int m_bh = tlac_common::as_i32(vs[g_v.bestHdr]);
    auto m_if1 = tlac_common::to_str_set(tlac_common::fcn_get_int(vs[g_v.inFlight], 1));
    auto m_if2 = tlac_common::to_str_set(tlac_common::fcn_get_int(vs[g_v.inFlight], 2));
    auto m_hb = tlac_common::to_str_vec(vs[g_v.hbPeers]);
    auto m_pb = tlac_common::to_str_set(vs[g_v.pbPeers]);
    std::string m_sp = tlac_common::as_str(vs[g_v.syncPeer]);
    std::string m_hp = tlac_common::as_str(vs[g_v.hsPhase]);
    int m_hw = tlac_common::as_i32(vs[g_v.hsWork]);
    int m_hc = tlac_common::as_i32(vs[g_v.hsComm]);
    int m_hbuf = tlac_common::as_i32(vs[g_v.hsBuf]);
    std::string m_ip = tlac_common::as_str(vs[g_v.inbPhase]);
    std::string m_iv = tlac_common::as_str(vs[g_v.inbVictim]);

    if (m_tip != c.tip || m_bh != c.best_hdr || m_if1 != c.in_flight.at(1) ||
        m_if2 != c.in_flight.at(2) || m_hb != c.hb_peers || m_pb != c.pb_peers ||
        m_sp != c.sync_peer || m_hp != c.hs_phase || m_hw != c.hs_work ||
        m_hc != c.hs_comm || m_hbuf != c.hs_buf || m_ip != c.inb_phase || m_iv != c.inb_victim) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "eclipse[hb_stall] step %zu (%s): mismatch tip=%d/%d bh=%d/%d if=%zu,%zu/%zu,%zu hb=%zu/%zu pb=%zu/%zu sp=%s/%s hs=%s/%s ip=%s/%s iv=%s/%s",
            step, label.c_str(), m_tip, c.tip, m_bh, c.best_hdr,
            m_if1.size(), m_if2.size(), c.in_flight.at(1).size(), c.in_flight.at(2).size(),
            m_hb.size(), c.hb_peers.size(), m_pb.size(), c.pb_peers.size(),
            m_sp.c_str(), c.sync_peer.c_str(), m_hp.c_str(), c.hs_phase.c_str(),
            m_ip.c_str(), c.inb_phase.c_str(), m_iv.c_str(), c.inb_victim.c_str());
    }
    return true;
}

std::pair<std::string, std::string> read_act_tag()
{
    tlac_v av = tlac_common::cur_var(g_v.act);
    std::string op = tlac_common::fcn_str_at(av, 1);
    std::string arg = (tlac_v_len(av) >= 2) ? tlac_common::fcn_str_at(av, 2) : "";
    return {std::move(op), std::move(arg)};
}

int bfs_reset_cb(void* raw, size_t)
{
    ensure_core();
    g_core->Reset();
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char*, size_t step_idx, size_t)
{
    auto [op, arg] = read_act_tag();
    std::string lbl = arg.empty() ? op : (op + "(" + arg + ")");
    if (!g_core->ApplyAction(op, arg)) {
        tlac_common::mismatch(false, "unknown action: %s", lbl.c_str());
        return TLAC_BFS_CB_STOP;
    }
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), step_idx, lbl, false));
}

int run_bfs_mode()
{
    tlac_common::BfsStats ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            ensure_core();
            g_core->Reset();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char*, size_t step_idx) {
            auto [op, arg] = read_act_tag();
            std::string lbl = arg.empty() ? op : (op + "(" + arg + ")");
            if (!g_core->ApplyAction(op, arg)) {
                tlac_common::mismatch(true, "unknown action: %s", lbl.c_str());
            }
            check_refinement(g_core->Observe(), step_idx, lbl, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

std::pair<CAddress, NodeSeconds> RealAddrManSelect(
    const AddrMan*, bool, const std::unordered_set<Network>&)
    asm("__real__ZNK7AddrMan6SelectEbRKSt13unordered_setI7NetworkSt4hashIS1_ESt8equal_toIS1_ESaIS1_EE");

std::pair<CAddress, NodeSeconds> WrapAddrManSelect(
    const AddrMan* self, bool new_only, const std::unordered_set<Network>& networks)
    asm("__wrap__ZNK7AddrMan6SelectEbRKSt13unordered_setI7NetworkSt4hashIS1_ESt8equal_toIS1_ESaIS1_EE");

std::pair<CAddress, NodeSeconds> WrapAddrManSelect(
    const AddrMan* self, bool new_only, const std::unordered_set<Network>& networks)
{
    if (!g_select_filter_active) {
        return RealAddrManSelect(self, new_only, networks);
    }
    if (!g_select_target.has_value()) {
        return {CAddress{}, NodeSeconds{0s}};
    }
    const CService target = *g_select_target;
    for (int i = 0; i < 8192; ++i) {
        auto res = RealAddrManSelect(self, new_only, networks);
        if (!res.first.IsValid()) break;
        if (static_cast<CService>(res.first) == target) return res;
    }
    return {CAddress{}, NodeSeconds{0s}};
}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
