#include "../../../tools/fuzz_tlac_common.h"
#include "txrelay_cfg.h"

#include <addrman.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <kernel/types.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <node/txorphanage.h>
#include <primitives/block.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <script/solver.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <array>
#include <functional>
#include <list>
#include <memory>
#include <mutex>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"txrelay_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 80;

struct Sent {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};
std::vector<Sent> g_sent;

struct PeerSpec {
    std::string name;
    bool out;
    bool noban;
    bool txid;
};

struct CoreObs {
    std::vector<std::string> mp;
    std::vector<std::string> orph;
    std::vector<std::string> unb;
    std::vector<std::string> sent_all;
    std::vector<std::string> req_all;
    std::vector<std::string> q_cnts;
    std::vector<std::string> srv;
    std::vector<std::string> wire;
    std::string inv_tag;
};

struct CoreHarness : TestChain100Setup {
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::map<std::string, CNode*> peers;
    std::map<std::string, bool> peer_txid;
    std::map<NodeId, std::string> id_to_peer;
    std::map<std::string, CTransactionRef> txs;
    std::map<uint256, std::string> names;
    NodeId next_id{0};
    NodeSeconds t0{};
    std::vector<std::string> outs;
    std::set<std::string> sent_all;
    std::set<std::string> req_all;
    std::string last_inv_tag;
    std::mutex log_mtx;
    bool capture_logs{false};
    std::vector<std::string> step_logs;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};
    bool in_session{false};

    CoreHarness() : TestChain100Setup{ChainType::REGTEST} {}

    ~CoreHarness()
    {
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        step_logs.clear();
    }

    bool LogHas(const std::string& needle)
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& s : step_logs) {
            if (s.find(needle) != std::string::npos) return true;
        }
        return false;
    }

    CAddress RandAddr()
    {
        CAddress a;
        do {
            a = CAddress{CService{CNetAddr{in_addr{m_rng.rand32()}}, 8333}, SERVICES};
        } while (!a.IsRoutable());
        return a;
    }

    void Setup()
    {
        mineBlocks(2);
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            if (!capture_logs) return;
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;
        t0 = NodeSeconds{std::chrono::seconds{GetTime()}};
        CScript p2pk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CTransactionRef t1 = MakeTransactionRef(CreateValidMempoolTransaction(m_coinbase_txns[0], 0, 1, coinbaseKey, p2pk, 49 * COIN, false));
        CTransactionRef t2 = MakeTransactionRef(CreateValidMempoolTransaction(t1, 0, 103, coinbaseKey, p2pk, 48 * COIN, false));
        CTransactionRef t3 = MakeTransactionRef(CreateValidMempoolTransaction(m_coinbase_txns[2], 0, 3, coinbaseKey, p2pk, 49 * COIN, false));
        CMutableTransaction bx = CreateValidMempoolTransaction(m_coinbase_txns[1], 0, 2, coinbaseKey, p2pk, 49 * COIN, false);
        bx.vin[0].scriptSig = CScript() << std::vector<unsigned char>(71, 1);
        CTransactionRef x = MakeTransactionRef(bx);
        CMutableTransaction bxb = CreateValidMempoolTransaction(t1, 0, 104, coinbaseKey, p2pk, 48 * COIN, false);
        bxb.vin[0].scriptSig = CScript() << std::vector<unsigned char>(71, 2);
        CTransactionRef xb = MakeTransactionRef(bxb);
        CTransactionRef xc = MakeTransactionRef(CreateValidMempoolTransaction(x, 0, 105, coinbaseKey, p2pk, 48 * COIN, false));
        txs = {{"t1", t1}, {"t2", t2}, {"t3", t3}, {"x", x}, {"xb", xb}, {"xc", xc}};
        for (const auto& [n, t] : txs) names[t->GetWitnessHash().ToUint256()] = n;
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };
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

    void Begin(const std::vector<PeerSpec>& ps)
    {
        if (in_session) End();
        SetMockTime(t0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        for (const auto& p : ps) {
            CNodeOptions node_opts{};
            if (p.noban) node_opts.permission_flags = NetPermissionFlags::NoBan;
            CNode* n = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "",
                                 p.out ? ConnectionType::OUTBOUND_FULL_RELAY : ConnectionType::INBOUND,
                                 false, 0, std::move(node_opts)};
            peerman->InitializeNode(*n, SERVICES);
            connman->AddTestNode(*n);
            peers[p.name] = n;
            peer_txid[p.name] = p.txid;
            id_to_peer[n->GetId()] = p.name;
            if (p.out) {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                peerman->SendMessages(*n);
            }
            Deliver(*n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                     int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                     uint64_t{m_rng.rand64() | 1}, std::string{}, int32_t{100}, true));
            if (!p.txid) Deliver(*n, NetMsg::Make(NetMsgType::WTXIDRELAY));
            Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
            Drain(*n);
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
        for (const auto& [name, n] : peers) {
            if (!n->fSuccessfullyConnected || n->fDisconnect) {
                std::fprintf(stderr, "fatal handshake %s\n", name.c_str());
                std::abort();
            }
        }
        SetMockTime(t0 + std::chrono::seconds{60});
        g_sent.clear();
        for (auto& [name, n] : peers) {
            connman->FlushSendBuffer(*n);
        }
        outs.clear();
        sent_all.clear();
        req_all.clear();
        last_inv_tag.clear();
        ClearLogs();
        in_session = true;
    }

    void End()
    {
        if (!in_session) return;
        for (CNode* n : connman->TestNodes()) peerman->FinalizeNode(*n);
        connman->ClearTestNodes();
        peers.clear();
        peer_txid.clear();
        id_to_peer.clear();
        sent_all.clear();
        req_all.clear();
        last_inv_tag.clear();
        ClearLogs();
        peerman.reset();
        connman.reset();
        g_sent.clear();
        outs.clear();
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& [_, t] : txs) {
            m_node.mempool->removeRecursive(*t, MemPoolRemovalReason::REPLACED);
            m_node.mempool->RemoveUnbroadcastTx(t->GetHash(), true);
        }
        in_session = false;
    }

    std::string Name(const uint256& h)
    {
        auto it = names.find(h);
        return it == names.end() ? "?" : it->second;
    }

    void Collect()
    {
        for (auto& m : g_sent) {
            std::string to;
            for (const auto& [name, n] : peers) {
                if (n->addr == m.addr) to = name;
            }
            DataStream s{m.data};
            if (m.type == NetMsgType::INV || m.type == NetMsgType::GETDATA || m.type == NetMsgType::NOTFOUND) {
                std::vector<CInv> v;
                s >> v;
                std::string k = m.type == NetMsgType::INV ? "inv" : m.type == NetMsgType::GETDATA ? "getdata" : "notfound";
                for (const auto& i : v) {
                    if (!i.IsGenTxMsg()) continue;
                    std::string tn = Name(i.hash);
                    outs.push_back(to + ":" + k + ":" + tn);
                    if (k == "inv") sent_all.insert(to + ":" + tn);
                    if (k == "getdata") req_all.insert(to + ":" + tn);
                }
            } else if (m.type == NetMsgType::TX) {
                CMutableTransaction t;
                s >> TX_WITH_WITNESS(t);
                outs.push_back(to + ":tx:" + Name(CTransaction{t}.GetWitnessHash().ToUint256()));
            }
        }
        g_sent.clear();
        for (auto& [_, n] : peers) connman->FlushSendBuffer(*n);
    }

    CoreObs Observe()
    {
        Collect();
        CoreObs o;
        {
            LOCK(m_node.mempool->cs);
            for (const auto& [n, t] : txs) {
                if (m_node.mempool->exists(t->GetWitnessHash())) o.mp.push_back(n);
            }
        }
        auto unb_txids = m_node.mempool->GetUnbroadcastTxs();
        for (const auto& [n, t] : txs) {
            if (unb_txids.contains(t->GetHash())) o.unb.push_back(n);
        }
        std::set<std::string> os;
        for (const auto& orph : peerman->GetOrphanTransactions()) {
            std::string tn = Name(orph.tx->GetWitnessHash().ToUint256());
            for (NodeId ann : orph.announcers) {
                auto it = id_to_peer.find(ann);
                os.insert(tn + ":" + (it == id_to_peer.end() ? "?" : it->second));
            }
        }
        o.orph.assign(os.begin(), os.end());
        auto pm_info = peerman->GetInfo();
        std::set<std::string> srv;
        for (const auto& [pname, n] : peers) {
            CNodeStateStats stats;
            int inv_to_send = peerman->GetNodeStateStats(n->GetId(), stats) ? stats.m_inv_to_send : 0;
            size_t bkl = n->IsInboundConn() ? pm_info.inbound_bucket.backlog_count : pm_info.outbound_bucket.backlog_count;
            o.q_cnts.push_back(pname + ":" + std::to_string(static_cast<size_t>(inv_to_send) + bkl));
            for (const auto& [tn, tx] : txs) {
                if (m_node.mempool->info_for_relay(tx->GetWitnessHash(), stats.m_last_inv_seq).tx != nullptr) {
                    srv.insert(pname + ":" + tn);
                }
            }
        }
        std::sort(o.mp.begin(), o.mp.end());
        std::sort(o.unb.begin(), o.unb.end());
        o.sent_all.assign(sent_all.begin(), sent_all.end());
        o.req_all.assign(req_all.begin(), req_all.end());
        o.srv.assign(srv.begin(), srv.end());
        o.wire = outs;
        std::sort(o.wire.begin(), o.wire.end());
        outs.clear();
        o.inv_tag = last_inv_tag;
        last_inv_tag.clear();
        return o;
    }

    void Inject(const std::string& t)
    {
        CTransactionRef tx = txs.at(t);
        {
            LOCK(cs_main);
            const auto r = m_node.chainman->ProcessTransaction(tx);
            if (r.m_result_type != MempoolAcceptResult::ResultType::VALID) std::abort();
        }
        m_node.mempool->AddUnbroadcastTx(tx->GetHash());
        peerman->InitiateTxBroadcastToAll(tx->GetWitnessHash());
    }

    void Recv(const std::string& p, const std::string& k, const std::string& t)
    {
        CNode& n = *peers.at(p);
        CTransactionRef tx = txs.at(t);
        bool use_txid = peer_txid.at(p);
        CInv inv{use_txid ? MSG_TX : MSG_WTX, tx->GetWitnessHash().ToUint256()};
        if (k == "inv") Deliver(n, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{inv}));
        if (k == "getdata") Deliver(n, NetMsg::Make(NetMsgType::GETDATA, std::vector<CInv>{inv}));
        if (k == "notfound") Deliver(n, NetMsg::Make(NetMsgType::NOTFOUND, std::vector<CInv>{inv}));
        if (k == "tx") Deliver(n, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        if (k == "inv") {
            ClearLogs();
            capture_logs = true;
            ProcessOnce(n);
            capture_logs = false;
            std::string prefix = "got inv: " + std::string(use_txid ? "tx " : "wtx ") + tx->GetWitnessHash().ToString() + " ";
            std::string tail = " peer=" + std::to_string(n.GetId());
            if (LogHas(prefix + "have" + tail)) last_inv_tag = "have";
            else if (LogHas(prefix + "new" + tail)) last_inv_tag = "new";
            else last_inv_tag = "missing";
        } else {
            ProcessOnce(n);
        }
    }

    bool ProcessOnce(CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        n.fPauseSend = false;
        return connman->ProcessMessagesOnce(n);
    }

    void Recon(const std::string& t)
    {
        std::set<NodeId> anns;
        for (const auto& orph : peerman->GetOrphanTransactions()) {
            if (Name(orph.tx->GetWitnessHash().ToUint256()) == t) {
                anns = orph.announcers;
                break;
            }
        }
        for (NodeId ann : anns) {
            auto it = id_to_peer.find(ann);
            if (it == id_to_peer.end()) continue;
            if (ProcessOnce(*peers.at(it->second))) break;
        }
    }

    void Send(const std::string& p)
    {
        CNode& n = *peers.at(p);
        LOCK(NetEventsInterface::g_msgproc_mutex);
        peerman->SendMessages(n);
    }

    void ConfirmBlock(const std::string& t)
    {
        CTransactionRef tx = txs.at(t);
        {
            LOCK2(cs_main, m_node.mempool->cs);
            m_node.mempool->removeForBlock({tx});
        }
        auto blk = std::make_shared<CBlock>();
        blk->nVersion = 1;
        blk->vtx = {m_coinbase_txns[0], tx};
        const CBlockIndex* tip = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
        m_node.validation_signals->RegisterValidationInterface(peerman.get());
        m_node.validation_signals->NewPoWValidBlock(tip, blk);
        m_node.validation_signals->BlockConnected(kernel::ChainstateRole{}, blk, tip);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        m_node.validation_signals->UnregisterValidationInterface(peerman.get());
    }
};

struct ModelSnapshot {
    std::vector<std::string> mp;
    std::vector<std::string> orph;
    std::vector<std::string> unb;
    std::vector<std::string> sent_all;
    std::vector<std::string> req_all;
    std::vector<std::string> q_cnts;
    std::vector<std::string> srv;
    std::map<std::string, std::set<std::string>> sent;
    std::map<std::pair<std::string, std::string>, bool> rq_qg;
    std::map<std::string, std::set<std::pair<std::string, std::string>>> ch_tx_nf;
};

struct VarIdx {
    int mp, orph, unb, sent, req, q, srv, rq, ch, lbl;
};

CoreHarness* g_core = nullptr;
VarIdx g_v;
std::vector<std::string> g_honest;
std::map<std::string, std::vector<PeerSpec>> g_peer_specs;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};
bool g_ran_bfs{false};

void dump_stats()
{
    if (g_ran_bfs) return;
    if (!tlac_common::env_flag("TLAC_STATS", false)) return;
    uint64_t max_d = 0;
    uint64_t cum = 0;
    uint64_t med = 0;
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

std::string tuple_str(tlac_v tup, int64_t idx)
{
    tlac_v out = 0;
    if (!tlac_common::fcn_try_get_int(tup, idx, &out)) return "";
    return tlac_common::as_str(out);
}

ModelSnapshot extract_model(const std::string& x)
{
    ModelSnapshot ms;
    tlac_v v_mp = tlac_common::cur_var(g_v.mp);
    tlac_v x_mp = 0;
    if (tlac_common::fcn_try_get_str(v_mp, x, &x_mp)) {
        ms.mp = tlac_common::to_str_vec(x_mp);
        std::sort(ms.mp.begin(), ms.mp.end());
    }

    tlac_v v_orph = tlac_common::cur_var(g_v.orph);
    tlac_v x_orph = 0;
    if (tlac_common::fcn_try_get_str(v_orph, x, &x_orph)) {
        std::set<std::string> os;
        size_t n = tlac_v_len(x_orph);
        for (size_t i = 0; i < n; ++i) {
            tlac_v tup = tlac_v_set_elem(x_orph, i);
            os.insert(tuple_str(tup, 1) + ":" + tuple_str(tup, 2));
        }
        ms.orph.assign(os.begin(), os.end());
    }

    tlac_v v_unb = tlac_common::cur_var(g_v.unb);
    tlac_v x_unb = 0;
    if (tlac_common::fcn_try_get_str(v_unb, x, &x_unb)) {
        ms.unb = tlac_common::to_str_vec(x_unb);
        std::sort(ms.unb.begin(), ms.unb.end());
    }

    tlac_v v_req = tlac_common::cur_var(g_v.req);
    tlac_v x_req = 0;
    if (tlac_common::fcn_try_get_str(v_req, x, &x_req)) {
        size_t n = tlac_v_len(x_req);
        for (size_t i = 0; i < n; ++i) {
            tlac_v tup = tlac_v_set_elem(x_req, i);
            ms.req_all.push_back(tuple_str(tup, 1) + ":" + tuple_str(tup, 2));
        }
        std::sort(ms.req_all.begin(), ms.req_all.end());
    }

    tlac_v v_sent = tlac_common::cur_var(g_v.sent);
    size_t ns = tlac_v_len(v_sent);
    for (size_t i = 0; i < ns; ++i) {
        tlac_v lk = tlac_v_fcn_key(v_sent, i);
        if (tuple_str(lk, 1) != x) continue;
        std::string m = tuple_str(lk, 2);
        tlac_v sset = tlac_v_fcn_val(v_sent, i);
        size_t sn = tlac_v_len(sset);
        auto& dst = ms.sent[m];
        for (size_t j = 0; j < sn; ++j) {
            std::string t = tlac_common::as_str(tlac_v_set_elem(sset, j));
            dst.insert(t);
            ms.sent_all.push_back(m + ":" + t);
        }
    }
    std::sort(ms.sent_all.begin(), ms.sent_all.end());

    std::map<std::string, size_t> q_map;
    tlac_v v_q = tlac_common::cur_var(g_v.q);
    size_t nq = tlac_v_len(v_q);
    for (size_t i = 0; i < nq; ++i) {
        tlac_v lk = tlac_v_fcn_key(v_q, i);
        if (tuple_str(lk, 1) != x) continue;
        std::string m = tuple_str(lk, 2);
        q_map[m] = tlac_v_len(tlac_v_fcn_val(v_q, i));
    }
    for (const auto& [m, cnt] : q_map) {
        ms.q_cnts.push_back(m + ":" + std::to_string(cnt));
    }

    tlac_v v_srv = tlac_common::cur_var(g_v.srv);
    size_t nsrv = tlac_v_len(v_srv);
    for (size_t i = 0; i < nsrv; ++i) {
        tlac_v lk = tlac_v_fcn_key(v_srv, i);
        if (tuple_str(lk, 1) != x) continue;
        std::string m = tuple_str(lk, 2);
        tlac_v sset = tlac_v_fcn_val(v_srv, i);
        size_t sn = tlac_v_len(sset);
        for (size_t j = 0; j < sn; ++j) {
            ms.srv.push_back(m + ":" + tlac_common::as_str(tlac_v_set_elem(sset, j)));
        }
    }
    std::sort(ms.srv.begin(), ms.srv.end());

    tlac_v v_rq = tlac_common::cur_var(g_v.rq);
    size_t nr = tlac_v_len(v_rq);
    for (size_t i = 0; i < nr; ++i) {
        tlac_v k = tlac_v_fcn_key(v_rq, i);
        if (tuple_str(k, 1) != x) continue;
        std::string m = tuple_str(k, 2);
        std::string t = tuple_str(k, 3);
        tlac_v rv = tlac_v_fcn_val(v_rq, i);
        tlac_v rs = 0, rc = 0;
        bool is_qg = tlac_common::rec_try_get(rv, "s", &rs) && tlac_common::rec_try_get(rv, "c", &rc) &&
                     std::strcmp(tlac_common::as_cstr(rs), "Q") == 0 && tlac_common::as_int(rc) == TXRELAY_G;
        ms.rq_qg[{m, t}] = is_qg;
    }

    tlac_v v_ch = tlac_common::cur_var(g_v.ch);
    size_t nc = tlac_v_len(v_ch);
    for (size_t i = 0; i < nc; ++i) {
        tlac_v lk = tlac_v_fcn_key(v_ch, i);
        if (tuple_str(lk, 1) != x) continue;
        std::string m = tuple_str(lk, 2);
        tlac_v cset = tlac_v_fcn_val(v_ch, i);
        size_t cn = tlac_v_len(cset);
        auto& dst = ms.ch_tx_nf[m];
        for (size_t j = 0; j < cn; ++j) {
            tlac_v msg = tlac_v_set_elem(cset, j);
            tlac_v mk = 0, mt = 0;
            if (tlac_common::rec_try_get(msg, "k", &mk) && tlac_common::rec_try_get(msg, "t", &mt)) {
                std::string ks = tlac_common::as_str(mk);
                if (ks == "tx" || ks == "notfound") dst.insert({ks, tlac_common::as_str(mt)});
            }
        }
    }
    return ms;
}

std::vector<std::string> expected_wire(const ModelSnapshot& prev, const ModelSnapshot& cur)
{
    std::vector<std::string> outs;
    for (const auto& [m, cur_s] : cur.sent) {
        auto pit = prev.sent.find(m);
        for (const auto& t : cur_s) {
            if (pit == prev.sent.end() || !pit->second.count(t)) {
                outs.push_back(m + ":inv:" + t);
            }
        }
    }
    for (const auto& [mt, qg] : cur.rq_qg) {
        if (qg) {
            auto pit = prev.rq_qg.find(mt);
            if (pit == prev.rq_qg.end() || !pit->second) {
                outs.push_back(mt.first + ":getdata:" + mt.second);
            }
        }
    }
    for (const auto& [m, cur_c] : cur.ch_tx_nf) {
        auto pit = prev.ch_tx_nf.find(m);
        for (const auto& kt : cur_c) {
            if (pit == prev.ch_tx_nf.end() || !pit->second.count(kt)) {
                outs.push_back(m + ":" + kt.first + ":" + kt.second);
            }
        }
    }
    std::sort(outs.begin(), outs.end());
    return outs;
}

bool check_obs(const CoreObs& c, const ModelSnapshot& prev, const ModelSnapshot& cur,
               const std::string& x, size_t step, const char* kind, bool abort_on_mismatch,
               const std::string& extra_wire = "", const std::string& exp_inv_tag = "")
{
    std::vector<std::string> m_wire = expected_wire(prev, cur);
    if (!extra_wire.empty()) {
        m_wire.push_back(extra_wire);
        std::sort(m_wire.begin(), m_wire.end());
    }
    if (c.mp != cur.mp || c.orph != cur.orph || c.unb != cur.unb ||
        c.sent_all != cur.sent_all || c.req_all != cur.req_all ||
        c.q_cnts != cur.q_cnts || c.srv != cur.srv ||
        c.wire != m_wire || c.inv_tag != exp_inv_tag) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txrelay mismatch on %s step %zu (%s): mp=%d orph=%d unb=%d sent=%d req=%d q=%d srv=%d wire=%d inv=%d(%s/%s)",
                                     x.c_str(), step, kind,
                                     (int)(c.mp == cur.mp), (int)(c.orph == cur.orph), (int)(c.unb == cur.unb),
                                     (int)(c.sent_all == cur.sent_all), (int)(c.req_all == cur.req_all),
                                     (int)(c.q_cnts == cur.q_cnts), (int)(c.srv == cur.srv),
                                     (int)(c.wire == m_wire), (int)(c.inv_tag == exp_inv_tag),
                                     c.inv_tag.c_str(), exp_inv_tag.c_str());
    }
    return true;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(dump_stats);
    g_core = new CoreHarness();
    g_core->Setup();
    tlac_common::init_model();
    g_v.mp = tlac_common::var_index("mp");
    g_v.orph = tlac_common::var_index("orph");
    g_v.unb = tlac_common::var_index("unb");
    g_v.sent = tlac_common::var_index("sent");
    g_v.req = tlac_common::var_index("req");
    g_v.q = tlac_common::var_index("q");
    g_v.srv = tlac_common::var_index("srv");
    g_v.rq = tlac_common::var_index("rq");
    g_v.ch = tlac_common::var_index("ch");
    g_v.lbl = tlac_common::var_index("lbl");

    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();
    tlac_v v_mp = tlac_common::cur_var(g_v.mp);
    for (size_t i = 0; i < tlac_v_len(v_mp); ++i) {
        g_honest.push_back(tlac_common::as_str(tlac_v_fcn_key(v_mp, i)));
    }
    std::sort(g_honest.begin(), g_honest.end());

    std::set<std::pair<std::string, std::string>> out_pairs = txrelay_out_pairs();
    std::set<std::pair<std::string, std::string>> txid_pairs = txrelay_txid_pairs();
    bool noban = (TXRELAY_NOBAN != 0);
    tlac_v v_sent = tlac_common::cur_var(g_v.sent);
    std::map<std::string, std::set<std::string>> pmap;
    for (size_t i = 0; i < tlac_v_len(v_sent); ++i) {
        tlac_v lk = tlac_v_fcn_key(v_sent, i);
        pmap[tuple_str(lk, 1)].insert(tuple_str(lk, 2));
    }
    for (const auto& h : g_honest) {
        std::vector<PeerSpec> ps;
        for (const auto& m : pmap[h]) {
            bool is_txid = txid_pairs.count({h, m}) > 0 || txid_pairs.count({m, h}) > 0;
            ps.push_back({m, out_pairs.count({h, m}) > 0, noban, is_txid});
        }
        g_peer_specs[h] = std::move(ps);
    }
}

struct BfsStep {
    std::string kind;
    std::string a2;
    std::string a3;
    std::string a4;
    std::string a5;
    std::string a6;
    size_t step_idx{0};
    std::vector<ModelSnapshot> snaps;
};

struct BfsCtx : tlac_common::BfsStats {
    bool has_beh{false};
    std::vector<ModelSnapshot> init_snaps;
    std::vector<BfsStep> steps;
};

BfsCtx* g_bfs_ctx = nullptr;

bool flush_pending(BfsCtx* c)
{
    if (!c->has_beh) return true;
    c->has_beh = false;
    for (size_t hi = 0; hi < g_honest.size(); ++hi) {
        const std::string& h = g_honest[hi];
        g_core->Begin(g_peer_specs.at(h));
        const ModelSnapshot* prev = &c->init_snaps[hi];
        CoreObs obs = g_core->Observe();
        c->compared++;
        if (!check_obs(obs, *prev, *prev, h, 0, "init", false)) {
            if (c->on_mismatch() == TLAC_BFS_CB_STOP) {
                c->steps.clear();
                return false;
            }
            continue;
        }
        for (const auto& s : c->steps) {
            bool acted = false;
            std::string extra_wire;
            std::string exp_inv_tag;
            if (s.kind == "inj" && s.a2 == h) {
                g_core->Inject(s.a3);
                acted = true;
            } else if (s.kind == "recv" && s.a3 == h) {
                g_core->Recv(s.a2, s.a4, s.a5);
                if (s.a4 == "inv") exp_inv_tag = s.a6;
                acted = true;
            } else if (s.kind == "send" && s.a2 == h) {
                g_core->Send(s.a3);
                acted = true;
            } else if (s.kind == "recon" && s.a2 == h) {
                g_core->Recon(s.a3);
                acted = true;
            } else if (s.kind == "block" && s.a2 == h) {
                g_core->ConfirmBlock(s.a3);
                acted = true;
            } else if (s.kind == "advgd" && s.a3 == h) {
                g_core->Recv(s.a2, "getdata", s.a4);
                extra_wire = s.a2 + ":" + s.a5 + ":" + s.a4;
                acted = true;
            } else if (s.kind == "tick") {
                SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::seconds{60});
                acted = true;
            }
            const ModelSnapshot& cur = s.snaps[hi];
            if (acted) {
                obs = g_core->Observe();
                c->compared++;
                if (!check_obs(obs, *prev, cur, h, s.step_idx, s.kind.c_str(), false, extra_wire, exp_inv_tag)) {
                    if (c->on_mismatch() == TLAC_BFS_CB_STOP) {
                        c->steps.clear();
                        return false;
                    }
                    break;
                }
            }
            prev = &cur;
        }
    }
    c->steps.clear();
    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    if (!flush_pending(c)) return TLAC_BFS_CB_STOP;
    c->steps.clear();
    c->init_snaps.resize(g_honest.size());
    for (size_t hi = 0; hi < g_honest.size(); ++hi) {
        c->init_snaps[hi] = extract_model(g_honest[hi]);
    }
    c->has_beh = true;
    return TLAC_BFS_CB_OK;
}

int bfs_step_cb(void* raw, const char*, size_t step_idx, size_t)
{
    auto* c = static_cast<BfsCtx*>(raw);
    tlac_v lbl = tlac_common::cur_var(g_v.lbl);
    std::string kind = tuple_str(lbl, 1);
    BfsStep s;
    s.kind = std::move(kind);
    s.step_idx = step_idx;
    if (s.kind == "inj" || s.kind == "send" || s.kind == "block" || s.kind == "recon") {
        s.a2 = tuple_str(lbl, 2);
        s.a3 = tuple_str(lbl, 3);
    } else if (s.kind == "recv" || s.kind == "advgd") {
        s.a2 = tuple_str(lbl, 2);
        s.a3 = tuple_str(lbl, 3);
        s.a4 = tuple_str(lbl, 4);
        s.a5 = tuple_str(lbl, 5);
        if (s.kind == "recv" && s.a4 == "inv") s.a6 = tuple_str(lbl, 6);
    }
    s.snaps.resize(g_honest.size());
    for (size_t hi = 0; hi < g_honest.size(); ++hi) {
        s.snaps[hi] = extract_model(g_honest[hi]);
    }
    c->steps.push_back(std::move(s));
    return TLAC_BFS_CB_OK;
}

size_t bfs_save_cb(void* raw, void** buf)
{
    auto* c = static_cast<BfsCtx*>(raw);
    flush_pending(c);
    size_t len = c->save(buf);
    if (tlac_common::is_bfs_shard() && g_core) {
        g_core->End();
        delete g_core;
        g_core = nullptr;
    }
    return len;
}

void bfs_done_cb()
{
    if (g_bfs_ctx) flush_pending(g_bfs_ctx);
    if (g_core) g_core->End();
}

int run_bfs_mode()
{
    g_ran_bfs = true;
    BfsCtx ctx;
    g_bfs_ctx = &ctx;
    int rc = tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, bfs_save_cb,
                                      tlac_common::bfs_stats_merge_cb<BfsCtx>, bfs_done_cb);
    g_bfs_ctx = nullptr;
    return rc;
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    if (size == 0) return 0;
    const std::string& x = g_honest[data[0] % g_honest.size()];
    ModelSnapshot prev;
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data + 1, size - 1, MAX_STEPS, false,
        [&](size_t) {
            g_core->Begin(g_peer_specs.at(x));
            prev = extract_model(x);
            CoreObs obs = g_core->Observe();
            check_obs(obs, prev, prev, x, 0, "init", true);
        },
        [&](const char*, size_t step_idx) {
            tlac_v lbl = tlac_common::cur_var(g_v.lbl);
            std::string kind = tuple_str(lbl, 1);
            ModelSnapshot cur = extract_model(x);

            bool acted = false;
            std::string extra_wire;
            std::string exp_inv_tag;
            if (kind == "inj" && tuple_str(lbl, 2) == x) {
                g_core->Inject(tuple_str(lbl, 3));
                acted = true;
            } else if (kind == "recv" && tuple_str(lbl, 3) == x) {
                std::string k = tuple_str(lbl, 4);
                g_core->Recv(tuple_str(lbl, 2), k, tuple_str(lbl, 5));
                if (k == "inv") exp_inv_tag = tuple_str(lbl, 6);
                acted = true;
            } else if (kind == "send" && tuple_str(lbl, 2) == x) {
                g_core->Send(tuple_str(lbl, 3));
                acted = true;
            } else if (kind == "recon" && tuple_str(lbl, 2) == x) {
                g_core->Recon(tuple_str(lbl, 3));
                acted = true;
            } else if (kind == "block" && tuple_str(lbl, 2) == x) {
                g_core->ConfirmBlock(tuple_str(lbl, 3));
                acted = true;
            } else if (kind == "advgd" && tuple_str(lbl, 3) == x) {
                std::string p = tuple_str(lbl, 2);
                std::string t = tuple_str(lbl, 4);
                std::string k = tuple_str(lbl, 5);
                g_core->Recv(p, "getdata", t);
                extra_wire = p + ":" + k + ":" + t;
                acted = true;
            } else if (kind == "tick") {
                SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::seconds{60});
                acted = true;
            }

            if (acted) {
                CoreObs obs = g_core->Observe();
                check_obs(obs, prev, cur, x, step_idx, kind.c_str(), true, extra_wire, exp_inv_tag);
            }
            prev = std::move(cur);
            reached = step_idx;
            return true;
        });
    g_core->End();
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
