#include "../../../tools/fuzz_tlac_common.h"
#include "cm_cfg.h"

#define private public
#include <net.h>
#undef private

#include <addrdb.h>
#include <addrman.h>
#include <addrman_impl.h>
#include <arith_uint256.h>
#include <chainparams.h>
#include <dbwrapper.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/block_template_manager.h>
#include <node/blockstorage.h>
#include <node/kernel_notifications.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <protocol.h>
#include <random.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <netbase.h>
#include <util/threadinterrupt.h>

#include <algorithm>
#include <array>
#include <cassert>
#include <condition_variable>
#include <functional>
#include <memory>
#include <mutex>
#include <set>
#include <thread>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"connman_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 24;

struct Sent {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};

struct VarIdx {
    int c{-1};
    int hs{-1};
    int rec{-1};
    int good{-1};
    int att{-1};
    int tryNew{-1};
    int anc{-1};
    int la{-1};
    int tie{-1};
    int cln{-1};
};

struct ModelObs {
    bool try_new{false};
    bool cln{false};
    int la{0};
    std::set<int64_t> tie;
    std::vector<int> anc;
    std::array<char, CM_N> c{};
    std::array<bool, CM_N> hs{};
    std::array<int, CM_N> rec{};
    std::array<bool, CM_N> good{};
    std::array<int, CM_N> att{};
};

std::vector<Sent> g_sent;
std::set<CService> g_dead;
VarIdx g_v;
bool g_model_init = false;
std::vector<std::string> g_typ;
std::vector<int> g_grp;

CAddress MakeAddr(int a, int b, int d)
{
    in_addr ia{};
    ia.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | uint32_t(d));
    return CAddress{CService{CNetAddr{ia}, 8333}, SERVICES};
}

CAddress MakeAddrV6(int d)
{
    in6_addr ia{};
    ia.s6_addr[0] = 0x20;
    ia.s6_addr[1] = 0x01;
    ia.s6_addr[2] = 0x48;
    ia.s6_addr[3] = 0x60;
    ia.s6_addr[15] = static_cast<uint8_t>(d);
    return CAddress{CService{CNetAddr{ia}, 8333}, SERVICES};
}

class LinkSock : public ZeroSock
{
public:
    int Connect(const sockaddr* sa, socklen_t len) const override
    {
        CService s;
        if (s.SetSockAddr(sa, len) && g_dead.contains(s)) {
            errno = ECONNREFUSED;
            return -1;
        }
        return 0;
    }
};

class StepInterrupt : public CThreadInterrupt
{
public:
    std::mutex m;
    std::condition_variable cv;
    std::atomic<bool> stop{false};
    bool go{false};
    size_t parks{0};
    std::optional<std::chrono::seconds> restore;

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
        if (restore) {
            SetMockTime(*restore);
            restore.reset();
        }
        ++parks;
        cv.notify_all();
        cv.wait(lk, [&] { return go || stop.load(); });
        go = false;
        return !stop.load();
    }
};

struct Link : TestChain100Setup {
    Link() : TestChain100Setup{ChainType::REGTEST, {.coins_db_in_memory = false, .block_tree_db_in_memory = false}}
    {
        WITH_LOCK(cs_main, m_node.chainman->ActiveChainstate().ForceFlushStateToDisk());
        m_node.connman.reset();
        m_node.peerman.reset();
        m_node.block_template_manager.reset();
        m_node.chainman.reset();
        ChainstateManager::Options chainman_opts{
            .chainparams = Params(),
            .datadir = m_args.GetDataDirNet(),
            .check_block_index = 1,
            .minimum_chain_work = arith_uint256{204},
            .notifications = *m_node.notifications,
            .signals = m_node.validation_signals.get(),
            .worker_threads_num = 2,
            .prevoutfetch_threads_num = 2,
        };
        const node::BlockManager::Options blockman_opts{
            .chainparams = chainman_opts.chainparams,
            .blocks_dir = m_args.GetBlocksDirPath(),
            .notifications = chainman_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = m_args.GetDataDirNet() / "blocks" / "index",
                .cache_bytes = m_kernel_cache_sizes.block_tree_db,
                .memory_only = false,
            },
        };
        m_node.chainman = std::make_unique<ChainstateManager>(*Assert(m_node.shutdown_signal), chainman_opts, blockman_opts);
        LoadVerifyActivateChainstate();
        CreateBlockTemplateManager();
    }

    std::unique_ptr<AddrMan> am;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    int n{0};
    int max_full{1};
    int fillers_n{7};
    int init_h{0};
    int lag_ticks{0};
    std::vector<std::string> typ;
    std::vector<int> grp;
    std::vector<CAddress> addrs;
    std::vector<CNode*> live;
    std::vector<int> stale_h;
    std::vector<CNode*> fillers;
    CNode* in_peer{nullptr};
    CNode* prot_filler{nullptr};
    CNode* lag_filler{nullptr};
    CNode* v6_filler{nullptr};
    std::chrono::seconds now{0};
    CScript script;
    bool active{false};
    bool opt{false};
    bool waited{false};
    std::shared_ptr<StepInterrupt> intr;
    std::thread opener;

    void Clock(std::chrono::seconds d)
    {
        now += d;
        SetMockTime(now);
    }

    void Setup(int nn, int mf, int mb, bool o, std::vector<std::string> t, std::vector<int> g)
    {
        n = nn;
        max_full = mf;
        fillers_n = 8 - mf;
        opt = o;
        typ = std::move(t);
        grp = std::move(g);
        addrs.clear();
        g_dead.clear();
        for (int i = 0; i < n; ++i) {
            addrs.push_back(MakeAddr(1, grp[i], i + 1));
            if (typ[i] == "dead") g_dead.insert(addrs[i]);
        }
        script = CScript() << ToByteVector(coinbaseKey.GetPubKey()) << OP_CHECKSIG;
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };
        CreateSock = [](int, int, int) -> std::unique_ptr<Sock> { return std::make_unique<LinkSock>(); };
        LOCK(cs_main);
        now = std::chrono::seconds{m_node.chainman->ActiveChain().Tip()->GetBlockTime()} + 60s;
        assert(mb == 2);
    }

    void StartOpener()
    {
        intr->stop = false;
        intr->go = false;
        size_t p0 = intr->parks;
        if (opt) {
            intr->restore = now;
            SetMockTime(now - 3h);
        }
        opener = std::thread([this] { connman->ThreadOpenConnections({}, {}); });
        std::unique_lock lk(intr->m);
        intr->cv.wait(lk, [&] { return intr->parks > p0; });
    }

    void StopOpener()
    {
        if (!opener.joinable()) return;
        (*intr)();
        opener.join();
    }

    void StepOpener()
    {
        std::unique_lock lk(intr->m);
        size_t p0 = intr->parks;
        intr->go = true;
        intr->cv.notify_all();
        intr->cv.wait(lk, [&] { return intr->parks > p0; });
    }

    bool SlotFree()
    {
        CountingSemaphoreGrant<> probe(*connman->semOutbound, true);
        return bool(probe);
    }

    int TipHeight() { return WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Height()); }

    CBlockHeader HeaderAt(int h)
    {
        LOCK(cs_main);
        return m_node.chainman->ActiveChain()[h]->GetBlockHeader();
    }

    std::vector<Sent> Take(CNode& node)
    {
        std::vector<Sent> r;
        for (auto& m : g_sent) {
            if (m.addr == node.addr) r.push_back(m);
        }
        std::erase_if(g_sent, [&](const Sent& m) { return m.addr == node.addr; });
        connman->FlushSendBuffer(node);
        if (!r.empty() && WITH_LOCK(node.m_sock_mutex, return !node.m_sock)) node.m_last_send = NodeClock::now();
        node.fPauseSend = false;
        return r;
    }

    void Deliver(CNode& node, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(node);
        (void)connman->ReceiveMsgFrom(node, std::move(m));
        node.fPauseSend = false;
        LOCK(NetEventsInterface::g_msgproc_mutex);
        while (!node.fDisconnect && connman->ProcessMessagesOnce(node)) {}
    }

    void Send(CNode& node)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        node.fPauseSend = false;
        peerman->SendMessages(node);
    }

    void Headers(CNode& node, const CBlockHeader& h)
    {
        std::vector<CBlock> v{CBlock{h}};
        Deliver(node, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(v)));
    }

    void Respond(CNode& node, const std::string& t, int stale)
    {
        for (auto& m : Take(node)) {
            if (node.fDisconnect) return;
            if (m.type == NetMsgType::PING && t != "stall") {
                uint64_t nonce;
                DataStream{m.data} >> nonce;
                Deliver(node, NetMsg::Make(NetMsgType::PONG, nonce));
            } else if (m.type == NetMsgType::GETHEADERS && t != "stall") {
                Headers(node, HeaderAt(t == "stale" ? stale : TipHeight()));
            }
        }
    }

    void Pump(CNode& node, const std::string& t, int stale)
    {
        for (int i = 0; i < 3 && !node.fDisconnect; ++i) {
            Send(node);
            Respond(node, t, stale);
        }
    }

    CNode* NewNode(const CAddress& addr, ConnectionType ct)
    {
        CNode* node = new CNode{connman->GetNewNodeId(), nullptr, addr, 0, 0, CAddress{}, "", ct, false, 0};
        node->AddRef();
        peerman->InitializeNode(*node, SERVICES);
        connman->AddTestNode(*node);
        Send(*node);
        Take(*node);
        return node;
    }

    bool Shake(CNode& node, bool relay)
    {
        Deliver(node, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES),
                                   int64_t{0}, int64_t{0}, CNetAddr::V1(CService{}), int64_t{0},
                                   CNetAddr::V1(CService{}), uint64_t{m_rng.rand64() | 1}, std::string{},
                                   int32_t(TipHeight()), relay));
        if (node.fDisconnect) return false;
        Deliver(node, NetMsg::Make(NetMsgType::VERACK));
        return node.fSuccessfullyConnected;
    }

    void MakeNode()
    {
        intr = std::make_shared<StepInterrupt>();
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *am, *m_node.netgroupman, Params(), true, intr);
        CConnman::Options opts;
        opts.m_max_automatic_connections = 16;
        connman->Init(opts);
        connman->semOutbound = std::make_unique<std::counting_semaphore<>>(std::min(connman->m_max_automatic_outbound, connman->m_max_automatic_connections));
        connman->fAddressesInitialized = true;
        WITH_LOCK(connman->m_anchors_mutex, connman->m_anchors = ReadAnchors(gArgs.GetDataDirNet() / "anchors.dat"));
        peerman = PeerManager::make(*connman, *am, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, {});
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        m_node.validation_signals->RegisterValidationInterface(peerman.get());
        live.assign(n, nullptr);
        stale_h.assign(n, 0);
        fillers.clear();
        in_peer = nullptr;
        prot_filler = nullptr;
        lag_filler = nullptr;
        v6_filler = nullptr;
        Clock(1s);
        bool in_ibd = m_node.chainman->IsInitialBlockDownload();
        CBlock ibd_blk;
        if (in_ibd) {
            in_peer = NewNode(MakeAddr(2, 200, 1), ConnectionType::INBOUND);
            Shake(*in_peer, false);
            Headers(*in_peer, HeaderAt(TipHeight() - 1));
            CNode* low = NewNode(MakeAddr(2, 201, 1), ConnectionType::OUTBOUND_FULL_RELAY);
            CountingSemaphoreGrant<> lg(*connman->semOutbound, true);
            low->grantOutbound = std::move(lg);
            Shake(*low, true);
            Headers(*low, HeaderAt(TipHeight() - 1));
            connman->DisconnectNodes();
            ibd_blk = CreateBlock({}, script);
        } else {
            CreateAndProcessBlock({}, script);
            in_peer = NewNode(MakeAddr(2, 200, 1), ConnectionType::INBOUND);
            Shake(*in_peer, false);
        }
        for (int i = 0; i < 4; ++i) {
            if (i == 3) {
                Headers(*in_peer, in_ibd ? static_cast<const CBlockHeader&>(ibd_blk) : HeaderAt(TipHeight()));
            }
            CNode* f = NewNode(MakeAddr(2, 100 + i, 1), ConnectionType::OUTBOUND_FULL_RELAY);
            CountingSemaphoreGrant<> g(*connman->semOutbound, true);
            f->grantOutbound = std::move(g);
            Shake(*f, true);
            if (in_ibd) {
                Headers(*f, static_cast<const CBlockHeader&>(ibd_blk));
            } else {
                Pump(*f, "h", 0);
            }
            if (i == 3) prot_filler = f;
            fillers.push_back(f);
        }
        if (in_ibd) {
            Send(*fillers[0]);
            Respond(*fillers[0], "h", 0);
            Deliver(*fillers[0], NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(ibd_blk)));
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
            for (auto* f : fillers) Pump(*f, "h", 0);
        }
        Pump(*in_peer, "h", 0);
        init_h = TipHeight();
        lag_ticks = 0;
        for (int i = 4; i < fillers_n; ++i) {
            CAddress fa = (i == fillers_n - 1) ? MakeAddrV6(1) : MakeAddr(2, 100 + i, 1);
            CNode* f = NewNode(fa, ConnectionType::OUTBOUND_FULL_RELAY);
            CountingSemaphoreGrant<> g(*connman->semOutbound, true);
            f->grantOutbound = std::move(g);
            Shake(*f, true);
            Pump(*f, "stale", init_h - 1);
            if (i == 4) lag_filler = f;
            if (i == fillers_n - 1) v6_filler = f;
            fillers.push_back(f);
        }
        for (auto* f : fillers) {
            auto ts = (f == prot_filler || f == v6_filler)
                ? NodeClock::time_point{std::chrono::seconds{-1}}
                : NodeClock::time_point{std::chrono::seconds{4000000000}};
            peerman->UpdateLastBlockAnnounceTime(f->GetId(), ts);
        }
        Sweep();
        waited = false;
        StartOpener();
    }

    void Destroy(bool clean)
    {
        if (!connman || !peerman) return;
        StopOpener();
        live.clear();
        fillers.clear();
        in_peer = nullptr;
        prot_filler = nullptr;
        lag_filler = nullptr;
        v6_filler = nullptr;
        connman->fAddressesInitialized = clean;
        connman->StopNodes();
        g_sent.clear();
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        peerman.reset();
        connman.reset();
    }

    void Begin()
    {
        End();
        Clock(3600s);
        am = std::make_unique<AddrMan>(*m_node.netgroupman, true, 0);
        for (int i = 0; i < n; ++i) {
            CAddress a = addrs[i];
            a.nTime = Now<NodeSeconds>() - 1h;
            am->Add({a}, MakeAddr(3, 1, i + 1));
        }
        assert(am->Size() == size_t(n));
        fs::remove(gArgs.GetDataDirNet() / "anchors.dat");
        std::vector<int> a0 = cm_anc0();
        if (!a0.empty()) {
            std::vector<CAddress> init_anc;
            for (int idx : a0) init_anc.push_back(addrs[idx - 1]);
            DumpAnchors(gArgs.GetDataDirNet() / "anchors.dat", init_anc);
        }
        MakeNode();
        active = true;
    }

    void End()
    {
        if (!active) return;
        Destroy(false);
        am.reset();
        active = false;
    }

    void Remove(int a)
    {
        live[a]->fDisconnect = true;
        Sweep();
    }

    int Peer(const CNode& node) const
    {
        for (int a = 0; a < n; ++a) {
            if (CService{node.addr} == CService{addrs[a]}) return a;
        }
        return -1;
    }

    void Refresh()
    {
        live.assign(n, nullptr);
        for (CNode* node : connman->TestNodes()) {
            int a = Peer(*node);
            if (a >= 0 && !node->fDisconnect) live[a] = node;
        }
    }

    void Sweep()
    {
        if (in_peer && in_peer->fDisconnect.load()) in_peer = nullptr;
        if (prot_filler && prot_filler->fDisconnect.load()) prot_filler = nullptr;
        if (lag_filler && lag_filler->fDisconnect.load()) lag_filler = nullptr;
        if (v6_filler && v6_filler->fDisconnect.load()) v6_filler = nullptr;
        std::erase_if(fillers, [](CNode* f) { return f->fDisconnect.load(); });
        connman->DisconnectNodes();
        Refresh();
    }

    void Inactivity()
    {
        const auto t{NodeClock::now()};
        for (CNode* node : connman->TestNodes()) {
            if (connman->InactivityCheck(*node, t)) node->fDisconnect = true;
        }
        Sweep();
    }

    void Open(const std::set<int64_t>& tie)
    {
        if (!SlotFree()) return;
        std::set<NodeId> before;
        for (CNode* node : connman->TestNodes()) before.insert(node->GetId());
        std::vector<std::string> added;
        for (int64_t t : tie) {
            added.push_back(addrs[t - 1].ToStringAddrPort());
            assert(connman->AddNode({added.back(), false}));
        }
        StepOpener();
        for (const auto& x : added) assert(connman->RemoveAddedNode(x));
        for (CNode* node : connman->TestNodes()) {
            if (before.contains(node->GetId())) continue;
            int a = Peer(*node);
            if (a < 0) continue;
            Send(*node);
            Take(*node);
            if (typ[a] == "mute") continue;
            stale_h[a] = TipHeight();
            if (!Shake(*node, node->IsFullOutboundConn())) continue;
            Pump(*node, typ[a], stale_h[a]);
        }
        Sweep();
        if (connman->GetTryNewOutboundPeer() && connman->GetExtraFullOutboundCount() > 0) {
            peerman->CheckForStaleTipAndEvictPeers();
            Sweep();
        }
    }

    void Block(int p)
    {
        CBlock b = CreateBlock({}, script);
        CNode& node = *live[p];
        Headers(node, static_cast<const CBlockHeader&>(b));
        Send(node);
        bool asked{false};
        for (auto& m : Take(node)) {
            if (m.type == NetMsgType::GETDATA) asked = true;
            if (m.type == NetMsgType::PING) {
                uint64_t nonce;
                DataStream{m.data} >> nonce;
                Deliver(node, NetMsg::Make(NetMsgType::PONG, nonce));
            }
        }
        for (int a = 0; a < n; ++a) {
            if (a != p && live[a] && (typ[a] == "h" || typ[a] == "drop")) {
                Headers(*live[a], static_cast<const CBlockHeader&>(b));
            }
        }
        if (asked) Deliver(node, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(b)));
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        CBlock b_fork = b;
        b_fork.nTime += 1;
        while (!CheckProofOfWork(b_fork.GetHash(), b_fork.nBits, Params().GetConsensus())) ++b_fork.nNonce;
        for (int a = 0; a < n; ++a) {
            if (a != p && live[a] && live[a]->IsFullOutboundConn() && (typ[a] == "h" || typ[a] == "drop")) {
                Headers(*live[a], static_cast<const CBlockHeader&>(b_fork));
                Deliver(*live[a], NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(b_fork)));
            }
        }
        for (auto* f : fillers) {
            if (f == prot_filler) continue;
            if (f == lag_filler && lag_ticks < 5) continue;
            Headers(*f, static_cast<const CBlockHeader&>(b));
        }
    }

    void PumpAll()
    {
        for (int a = 0; a < n; ++a) {
            if (live[a] && live[a]->fSuccessfullyConnected) Pump(*live[a], typ[a], stale_h[a]);
        }
        if (in_peer && !in_peer->fDisconnect) Pump(*in_peer, "h", 0);
        for (auto* f : fillers) {
            if (f == prot_filler) {
                Pump(*f, "stale", init_h);
            } else if (f == lag_filler && lag_ticks <= 5) {
                Pump(*f, "stale", lag_ticks <= 1 ? init_h - 1 : init_h);
            } else {
                Pump(*f, "h", 0);
            }
        }
    }

    void Wait()
    {
        Clock(60s);
        waited = true;
        Inactivity();
    }

    void Tick(int p)
    {
        StopOpener();
        Clock(waited ? 300s : 360s);
        waited = false;
        ++lag_ticks;
        if (lag_ticks == 1) {
            for (auto* f : fillers) {
                if (f != prot_filler && f != lag_filler) Headers(*f, HeaderAt(TipHeight()));
            }
        } else if (lag_ticks == 2 && lag_filler) {
            Headers(*lag_filler, HeaderAt(init_h));
        }
        Inactivity();
        PumpAll();
        Sweep();
        if (lag_ticks == 5 && lag_filler) {
            Headers(*lag_filler, HeaderAt(TipHeight()));
            Pump(*lag_filler, "h", 0);
        }
        if (p >= 0 && live[p]) Block(p);
        PumpAll();
        peerman->CheckForStaleTipAndEvictPeers();
        Sweep();
        StartOpener();
    }

    void Restart(bool clean)
    {
        Destroy(clean);
        DataStream ss;
        ss << *am;
        am = std::make_unique<AddrMan>(*m_node.netgroupman, true, 0);
        ss >> *am;
        MakeNode();
    }

    int Index(const CService& s) const
    {
        for (int a = 0; a < n; ++a) {
            if (addrs[a] == s) return a + 1;
        }
        return 0;
    }

    bool CheckState(const ModelObs& m, bool abort_on_fail) const
    {
        bool c_try = connman->GetTryNewOutboundPeer();
        std::vector<int> c_anc;
        for (const auto& x : WITH_LOCK(connman->m_anchors_mutex, return connman->m_anchors)) c_anc.push_back(Index(x));
        int m_nf = 0;
        for (int a = 0; a < n; ++a) {
            if (m.c[a] == 'F' && m.hs[a]) ++m_nf;
        }
        int c_nf = connman->GetFullOutboundConnCount();
        if (c_try != m.try_new || c_anc != m.anc || fillers.size() != size_t(fillers_n) || !in_peer || c_nf != fillers_n + m_nf) {
            return tlac_common::mismatch(abort_on_fail, "top mismatch: tryNew=%d/%d anc_sz=%zu/%zu fillers=%zu/%d in=%d nf=%d/%d",
                                         (int)m.try_new, (int)c_try, m.anc.size(), c_anc.size(),
                                         fillers.size(), fillers_n, (int)(in_peer != nullptr), fillers_n + m_nf, c_nf);
        }

        std::map<int, std::pair<AddrInfo, bool>> info;
        for (bool tried : {false, true}) {
            for (const auto& [ai, pos] : am->GetEntries(tried)) {
                int i = Index(ai);
                if (i) info.emplace(i, std::make_pair(ai, tried));
            }
        }
        for (int a = 0; a < n; ++a) {
            CNode* p = live[a];
            char cc = !p ? '-' : p->IsFeelerConn() ? 'E' : p->IsBlockOnlyConn() ? 'B' : p->IsFullOutboundConn() ? 'F' : '?';
            bool c_hs = (p && p->fSuccessfullyConnected);
            auto it = info.find(a + 1);
            bool c_good = (it != info.end() && it->second.second);
            int c_att = (it == info.end()) ? 9 : std::min(it->second.first.nAttempts, 2);
            bool c_rec = (it != info.end() && Now<NodeSeconds>() - it->second.first.m_last_try < 10min);
            bool m_rec = (m.rec[a] < CM_R);
            if (cc != m.c[a] || c_hs != m.hs[a] || c_good != m.good[a] ||
                c_att != m.att[a] || c_rec != m_rec) {
                return tlac_common::mismatch(
                    abort_on_fail,
                    "peer %d mismatch: c=%c/%c hs=%d/%d good=%d/%d att=%d/%d rec=%d/%d",
                    a + 1, m.c[a], cc, (int)m.hs[a], (int)c_hs,
                    (int)m.good[a], (int)c_good, m.att[a], c_att, (int)m_rec, (int)c_rec);
            }
        }
        return true;
    }
};

Link* g_link = nullptr;
size_t g_begin_cnt = 0;

void cleanup_core()
{
    if (g_link) {
        g_link->End();
        delete g_link;
        g_link = nullptr;
    }
    tlac_common::cleanup_pid_tmp();
}

void ensure_core_once()
{
    tlac_common::global_tmp().ensure("connman_tlac");
    if (!g_link) {
        g_link = new Link();
        g_link->Setup(CM_N, CM_MAX_FULL, CM_MAX_BLOCK, CM_OPT, g_typ, g_grp);
        g_begin_cnt = 0;
    }
}

void init_model_once()
{
    if (g_model_init) return;
    g_model_init = true;
    std::atexit(cleanup_core);
    g_typ = cm_typ();
    g_grp = cm_grp();
    tlac_common::init_model();
    g_v.c = tlac_common::var_index("c");
    g_v.hs = tlac_common::var_index("hs");
    g_v.rec = tlac_common::var_index("rec");
    g_v.good = tlac_common::var_index("good");
    g_v.att = tlac_common::var_index("att");
    g_v.tryNew = tlac_common::var_index("tryNew");
    g_v.anc = tlac_common::var_index("anc");
    g_v.la = tlac_common::var_index("la");
    g_v.tie = tlac_common::var_index("tie");
    g_v.cln = tlac_common::var_index("cln");
}

ModelObs read_model_obs()
{
    ModelObs m;
    m.try_new = tlac_common::as_bool(tlac_common::cur_var(g_v.tryNew));
    m.cln = tlac_common::as_bool(tlac_common::cur_var(g_v.cln));
    m.la = tlac_common::as_i32(tlac_common::cur_var(g_v.la));
    m.tie = tlac_common::to_int_set(tlac_common::cur_var(g_v.tie));
    tlac_v vanc = tlac_common::cur_var(g_v.anc);
    size_t alen = tlac_v_len(vanc);
    for (size_t i = 1; i <= alen; ++i) {
        m.anc.push_back(static_cast<int>(tlac_common::fcn_int_at(vanc, static_cast<int64_t>(i))));
    }
    tlac_v vc = tlac_common::cur_var(g_v.c);
    tlac_v vhs = tlac_common::cur_var(g_v.hs);
    tlac_v vrec = tlac_common::cur_var(g_v.rec);
    tlac_v vgood = tlac_common::cur_var(g_v.good);
    tlac_v vatt = tlac_common::cur_var(g_v.att);
    for (int i = 0; i < CM_N; ++i) {
        m.c[i] = tlac_common::as_cstr(tlac_common::fcn_get_int(vc, i + 1))[0];
        m.hs[i] = tlac_common::fcn_bool_at(vhs, i + 1);
        m.rec[i] = static_cast<int>(tlac_common::fcn_int_at(vrec, i + 1));
        m.good[i] = tlac_common::fcn_bool_at(vgood, i + 1);
        m.att[i] = static_cast<int>(tlac_common::fcn_int_at(vatt, i + 1));
    }
    return m;
}

struct Session {
    ModelObs prev;

    void reset(const ModelObs& init_obs)
    {
        if (g_link && g_begin_cnt >= 256) {
            g_link->End();
            delete g_link;
            g_link = nullptr;
        }
        ensure_core_once();
        g_link->Begin();
        ++g_begin_cnt;
        prev = init_obs;
    }

    void end()
    {
        if (g_link) g_link->End();
    }

    bool apply(const char* act, const ModelObs& cur)
    {
        if (std::strcmp(act, "Tick") == 0) {
            g_link->Tick(cur.la < 0 ? -cur.la - 1 : -1);
        } else if (std::strcmp(act, "Wait") == 0) {
            g_link->Wait();
        } else if (std::strcmp(act, "Open") == 0 || std::strcmp(act, "OpenAnchor") == 0 || std::strcmp(act, "Timer") == 0) {
            g_link->Open(cur.tie);
        } else if (std::strcmp(act, "Drop") == 0) {
            int d = -1;
            for (int i = 0; i < CM_N; ++i) {
                if (prev.c[i] != '-' && cur.c[i] == '-') d = i;
            }
            if (d < 0 || !g_link->live[d]) return false;
            g_link->Remove(d);
        } else if (std::strcmp(act, "Restart") == 0) {
            g_link->Restart(cur.cln);
        } else {
            return false;
        }
        prev = cur;
        return true;
    }
};

int run_bfs_mode()
{
    Session sess;
    return tlac_common::run_bfs(
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            sess.reset(init_obs);
            return g_link->CheckState(init_obs, false);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!sess.apply(act, cur)) return tlac_common::mismatch(false, "unknown action: %s", act);
            return g_link->CheckState(cur, false);
        },
        [&]() {
            sess.end();
            cleanup_core();
        });
}

int run_fuzz_input(const uint8_t* data, size_t size)
{
    Session s;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            ModelObs init_obs = read_model_obs();
            s.reset(init_obs);
            g_link->CheckState(init_obs, true);
        },
        [&](const char* act, size_t) {
            ModelObs cur = read_model_obs();
            if (!s.apply(act, cur)) tlac_common::mismatch(true, "unknown action: %s", act);
            g_link->CheckState(cur, true);
            return true;
        });
    s.end();
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_input)
