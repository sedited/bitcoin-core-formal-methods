#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <script/script.h>
#include <script/solver.h>
#include <streams.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>

#include <arpa/inet.h>
#include <functional>
#include <memory>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"txrelay_dos_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 12;

struct Sent {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};
std::vector<Sent> g_sent;

CService MakeV1(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
    in_addr ip{};
    ip.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | (uint32_t(c) << 8) | uint32_t(d));
    return CService{CNetAddr{ip}, 8333};
}

struct Harness : TestChain100Setup {
    NetGroupManager ngm{NetGroupManager::NoAsmap()};
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* p1{nullptr};
    CNode* p2{nullptr};
    CScript p2pk;
    CTransactionRef t1;
    CTransactionRef t2;
    CTransactionRef bad_tx;
    std::vector<CTransactionRef> burst_txs;
    NodeId next_id{0};
    int64_t now_sec{0};
    bool p1_conn{true};
    int inv_flushed{0};
    int echo_count{0};
    int bucket_throttled{0};
    int feefilter_paced{0};

    Harness() : TestChain100Setup{ChainType::REGTEST}
    {
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        p2pk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        for (int i = 0; i < 3; ++i) {
            CreateAndProcessBlock({}, p2pk);
        }
        CMutableTransaction split;
        split.version = 2;
        split.vin.emplace_back(m_coinbase_txns[2]->GetHash(), 0);
        for (int i = 0; i < 42; ++i) {
            split.vout.emplace_back(COIN, p2pk);
        }
        std::vector<unsigned char> split_sig;
        const uint256 split_sh = SignatureHash(p2pk, split, 0, SIGHASH_ALL, 0, SigVersion::BASE);
        if (!coinbaseKey.Sign(split_sh, split_sig)) std::abort();
        split_sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        split.vin[0].scriptSig = CScript{} << split_sig;
        CTransactionRef split_ref = MakeTransactionRef(split);
        CreateAndProcessBlock({split}, p2pk);
        for (int i = 0; i < 42; ++i) {
            burst_txs.push_back(MakeTransactionRef(CreateValidMempoolTransaction(split_ref, i, 200 + i, coinbaseKey, p2pk, COIN - 10'000, false)));
        }

        t1 = MakeTransactionRef(CreateValidMempoolTransaction(m_coinbase_txns[0], 0, 1, coinbaseKey, p2pk, 49 * COIN, false));
        t2 = MakeTransactionRef(CreateValidMempoolTransaction(t1, 0, 101, coinbaseKey, p2pk, 48 * COIN, false));
        CMutableTransaction bx = CreateValidMempoolTransaction(m_coinbase_txns[1], 0, 2, coinbaseKey, p2pk, 49 * COIN, false);
        bx.vin[0].scriptSig = CScript() << std::vector<unsigned char>(71, 1);
        bad_tx = MakeTransactionRef(bx);
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };
    }

    ~Harness()
    {
        Teardown();
    }

    void Teardown()
    {
        if (connman) {
            for (CNode* n : connman->TestNodes()) {
                if (n == p1 && !p1_conn) continue;
                peerman->FinalizeNode(*n);
            }
            connman->ClearTestNodes();
        }
        p1 = nullptr;
        p2 = nullptr;
        peerman.reset();
        connman.reset();
        addrman.reset();
    }

    void DeliverTo(ConnmanTestMsg& cm, CNode& n, CSerializedNetMsg&& m)
    {
        cm.FlushSendBuffer(n);
        (void)cm.ReceiveMsgFrom(n, std::move(m));
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        DeliverTo(*connman, n, std::move(m));
    }

    void DrainProcessOn(ConnmanTestMsg& cm, CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16; ++i) {
            n.fPauseSend = false;
            if (!cm.ProcessMessagesOnce(n)) break;
        }
    }

    void DrainProcess(CNode& n)
    {
        DrainProcessOn(*connman, n);
    }

    CNode* MakePeerOn(ConnmanTestMsg& cm, PeerManager& pm, uint8_t oct1, uint8_t idx, ConnectionType ct = ConnectionType::INBOUND)
    {
        CAddress paddr{MakeV1(oct1, idx, 1, 1), SERVICES};
        CNode* n = new CNode{++next_id, nullptr, paddr, 0, 0, CAddress{}, "", ct, false, 0};
        pm.InitializeNode(*n, SERVICES);
        cm.AddTestNode(*n);
        DeliverTo(cm, *n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), now_sec,
                                       int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                       static_cast<uint64_t>(100 + idx), std::string{"/test/"}, int32_t{104}, true));
        DrainProcessOn(cm, *n);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            pm.SendMessages(*n);
        }
        DeliverTo(cm, *n, NetMsg::Make(NetMsgType::WTXIDRELAY));
        DeliverTo(cm, *n, NetMsg::Make(NetMsgType::VERACK));
        DrainProcessOn(cm, *n);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            pm.SendMessages(*n);
        }
        cm.FlushSendBuffer(*n);
        return n;
    }

    CNode* MakePeer(uint8_t idx)
    {
        return MakePeerOn(*connman, *peerman, 100, idx);
    }

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        std::vector<CTransactionRef> rem;
        for (const auto& tx : {t1, t2}) {
            if (m_node.mempool->exists(tx->GetHash())) rem.push_back(tx);
        }
        for (const auto& tx : burst_txs) {
            if (m_node.mempool->exists(tx->GetHash())) rem.push_back(tx);
        }
        for (const auto& tx : rem) {
            m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
        }
    }

    void Reset()
    {
        Teardown();
        ClearMempool();
        g_sent.clear();
        now_sec = 1700000000;
        SetMockTime(std::chrono::seconds{now_sec});
        addrman = std::make_unique<AddrMan>(ngm, true, 0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *addrman, ngm, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);
        p1 = MakePeer(1);
        p2 = MakePeer(2);
        g_sent.clear();
        p1_conn = true;
        inv_flushed = 0;
        echo_count = 0;
        bucket_throttled = 0;
        feefilter_paced = 0;
    }

    int CountSentTxInvs(const CNode& target)
    {
        int cnt = 0;
        for (const auto& s : g_sent) {
            if (s.type != NetMsgType::INV) continue;
            if (static_cast<const CService&>(s.addr) != static_cast<const CService&>(target.addr)) continue;
            DataStream ds{s.data};
            std::vector<CInv> invs;
            ds >> invs;
            for (const auto& inv : invs) {
                if (inv.IsGenTxMsg()) ++cnt;
            }
        }
        return cnt;
    }

    int CountSentType(const CNode& target, const std::string& mtype)
    {
        int cnt = 0;
        for (const auto& s : g_sent) {
            if (s.type != mtype) continue;
            if (static_cast<const CService&>(s.addr) != static_cast<const CService&>(target.addr)) continue;
            ++cnt;
        }
        return cnt;
    }

    void RecvOrphanChild()
    {
        g_sent.clear();
        Deliver(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*t2)));
        DrainProcess(*p1);
    }

    void RecvValidParent()
    {
        g_sent.clear();
        Deliver(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*t1)));
        DrainProcess(*p1);
        now_sec += 1;
        SetMockTime(std::chrono::seconds{now_sec});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p1);
        }
        connman->FlushSendBuffer(*p1);
        echo_count += CountSentTxInvs(*p1);
    }

    void RecvInvalidTx()
    {
        g_sent.clear();
        Deliver(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*bad_tx)));
        DrainProcess(*p1);
    }

    void SendBeforeTrickle()
    {
        g_sent.clear();
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p2);
        }
        connman->FlushSendBuffer(*p2);
        inv_flushed += CountSentTxInvs(*p2);
    }

    void TrickleFlush()
    {
        g_sent.clear();
        now_sec += 120;
        SetMockTime(std::chrono::seconds{now_sec});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p2);
        }
        connman->FlushSendBuffer(*p2);
        inv_flushed += CountSentTxInvs(*p2);
    }

    void SecondFlush()
    {
        g_sent.clear();
        now_sec += 120;
        SetMockTime(std::chrono::seconds{now_sec});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p2);
        }
        connman->FlushSendBuffer(*p2);
        inv_flushed += CountSentTxInvs(*p2);
    }

    void DisconnectSender()
    {
        peerman->FinalizeNode(*p1);
        p1_conn = false;
    }

    void CheckInvBucketThrottle()
    {
        const int64_t saved_now = now_sec;
        AddrMan lam{ngm, true, 0};
        ConnmanTestMsg lcm{0x2345, 0x2345, lam, ngm, Params()};
        PeerManager::Options lopts;
        lopts.deterministic_rng = true;
        lopts.tx_send_rate = 1;
        auto lpm = PeerManager::make(lcm, lam, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, lopts);
        lcm.SetMsgProc(lpm.get());
        lcm.SetCaptureMessages(true);
        CNode* lp1 = MakePeerOn(lcm, *lpm, 101, 1, ConnectionType::INBOUND);
        CNode* lp2 = MakePeerOn(lcm, *lpm, 101, 2, ConnectionType::INBOUND);
        CNode* lout = MakePeerOn(lcm, *lpm, 101, 3, ConnectionType::OUTBOUND_FULL_RELAY);
        for (int i = 0; i < 40; ++i) {
            DeliverTo(lcm, *lp1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*burst_txs[i])));
            DrainProcessOn(lcm, *lp1);
        }
        const auto info1 = lpm->GetInfo();
        const bool throttled = (info1.inbound_bucket.backlog_count > 0 && info1.inbound_bucket.count_bucket <= 0.0);
        const bool out_faster = (info1.outbound_bucket.count_bucket >= info1.inbound_bucket.count_bucket);
        SetMockTime(std::chrono::seconds{saved_now + 20});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            lpm->SendMessages(*lp2);
        }
        const auto info2 = lpm->GetInfo();
        const bool drained = (info2.inbound_bucket.backlog_count == 0);
        bucket_throttled = (throttled && out_faster && drained) ? 1 : 0;

        for (CNode* n : {lp1, lp2, lout}) {
            lpm->FinalizeNode(*n);
        }
        lcm.ClearTestNodes();
        {
            LOCK2(cs_main, m_node.mempool->cs);
            for (const auto& tx : burst_txs) {
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
                }
            }
        }
        SetMockTime(std::chrono::seconds{saved_now});
    }

    void CheckFeefilterPacing()
    {
        const int64_t saved_now = now_sec;
        bilingual_str err;
        CTxMemPool local_mp{CTxMemPool::Options{}, err};
        AddrMan lam{ngm, true, 0};
        ConnmanTestMsg lcm{0x3456, 0x3456, lam, ngm, Params()};
        PeerManager::Options lopts;
        lopts.deterministic_rng = true;
        auto lpm = PeerManager::make(lcm, lam, nullptr, *m_node.chainman, local_mp, *m_node.warnings, lopts);
        lcm.SetMsgProc(lpm.get());
        lcm.SetCaptureMessages(true);
        CNode* fp = MakePeerOn(lcm, *lpm, 102, 1, ConnectionType::INBOUND);
        {
            LOCK2(cs_main, local_mp.cs);
            auto cs = local_mp.GetChangeSet();
            cs->StageAddition(burst_txs[41], 100'000, 0, 1, 0, false, 4, LockPoints{});
            cs->Apply();
            local_mp.TrimToSize(0);
        }
        g_sent.clear();
        SetMockTime(std::chrono::seconds{saved_now + 1});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            lpm->SendMessages(*fp);
        }
        lcm.FlushSendBuffer(*fp);
        const int immediate_ff = CountSentType(*fp, NetMsgType::FEEFILTER);

        g_sent.clear();
        SetMockTime(std::chrono::seconds{saved_now + 310});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            lpm->SendMessages(*fp);
        }
        lcm.FlushSendBuffer(*fp);
        const int delayed_ff = CountSentType(*fp, NetMsgType::FEEFILTER);

        feefilter_paced = (immediate_ff == 0 && delayed_ff == 1) ? 1 : 0;

        lpm->FinalizeNode(*fp);
        lcm.ClearTestNodes();
        SetMockTime(std::chrono::seconds{saved_now});
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "RecvOrphanChild") == 0) {
            RecvOrphanChild();
        } else if (std::strcmp(act, "RecvValidParent") == 0) {
            RecvValidParent();
        } else if (std::strcmp(act, "RecvInvalidTx") == 0) {
            RecvInvalidTx();
        } else if (std::strcmp(act, "SendBeforeTrickle") == 0) {
            SendBeforeTrickle();
        } else if (std::strcmp(act, "TrickleFlush") == 0) {
            TrickleFlush();
        } else if (std::strcmp(act, "SecondFlush") == 0) {
            SecondFlush();
        } else if (std::strcmp(act, "DisconnectSender") == 0) {
            DisconnectSender();
        } else if (std::strcmp(act, "CheckInvBucketThrottle") == 0) {
            CheckInvBucketThrottle();
        } else if (std::strcmp(act, "CheckFeefilterPacing") == 0) {
            CheckFeefilterPacing();
        } else {
            return false;
        }
        return true;
    }
};

struct VarIdx {
    int p1Conn{-1};
    int t1InMp{-1};
    int t2InMp{-1};
    int orphanHeld{-1};
    int invQueued{-1};
    int invFlushed{-1};
    int echoCount{-1};
    int bucketThrottled{-1};
    int feefilterPaced{-1};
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
    if (!g_core) {
        tlac_common::init_pid_tmp("txrelay_dos_tlac");
        g_core = new Harness();
    }
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.p1Conn = tlac_common::var_index("p1Conn");
    g_v.t1InMp = tlac_common::var_index("t1InMp");
    g_v.t2InMp = tlac_common::var_index("t2InMp");
    g_v.orphanHeld = tlac_common::var_index("orphanHeld");
    g_v.invQueued = tlac_common::var_index("invQueued");
    g_v.invFlushed = tlac_common::var_index("invFlushed");
    g_v.echoCount = tlac_common::var_index("echoCount");
    g_v.bucketThrottled = tlac_common::var_index("bucketThrottled");
    g_v.feefilterPaced = tlac_common::var_index("feefilterPaced");
}

bool check_obs(const Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    int c_p1c = h.p1_conn ? 1 : 0;
    int c_t1 = h.m_node.mempool->exists(h.t1->GetHash()) ? 1 : 0;
    int c_t2 = h.m_node.mempool->exists(h.t2->GetHash()) ? 1 : 0;
    int c_orph = !h.peerman->GetOrphanTransactions().empty() ? 1 : 0;
    CNodeStateStats p2_stats;
    int p2_inv = (h.p2 && h.peerman->GetNodeStateStats(h.p2->GetId(), p2_stats)) ? p2_stats.m_inv_to_send : 0;
    auto pm_info = h.peerman->GetInfo();
    int c_iq = (p2_inv > 0 || pm_info.inbound_bucket.backlog_count > 0) ? 1 : 0;
    int c_if = h.inv_flushed;
    int c_ec = h.echo_count;
    int c_bt = h.bucket_throttled;
    int c_fp = h.feefilter_paced;

    int m_p1c = tlac_common::as_bool(tlac_common::cur_var(g_v.p1Conn)) ? 1 : 0;
    int m_t1 = tlac_common::as_bool(tlac_common::cur_var(g_v.t1InMp)) ? 1 : 0;
    int m_t2 = tlac_common::as_bool(tlac_common::cur_var(g_v.t2InMp)) ? 1 : 0;
    int m_orph = tlac_common::as_bool(tlac_common::cur_var(g_v.orphanHeld)) ? 1 : 0;
    int m_iq = tlac_common::as_bool(tlac_common::cur_var(g_v.invQueued)) ? 1 : 0;
    int64_t m_if = tlac_common::as_int(tlac_common::cur_var(g_v.invFlushed));
    int64_t m_ec = tlac_common::as_int(tlac_common::cur_var(g_v.echoCount));
    int64_t m_bt = tlac_common::as_int(tlac_common::cur_var(g_v.bucketThrottled));
    int64_t m_fp = tlac_common::as_int(tlac_common::cur_var(g_v.feefilterPaced));

    if (c_p1c != m_p1c || c_t1 != m_t1 || c_t2 != m_t2 || c_orph != m_orph ||
        c_iq != m_iq || c_if != m_if || c_ec != m_ec || c_bt != m_bt || c_fp != m_fp) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txrelay_dos mismatch step %zu (%s): got=(%d,%d,%d,%d,%d,%d,%d,%d,%d) exp=(%d,%d,%d,%d,%d,%lld,%lld,%lld,%lld)",
                                     step, act, c_p1c, c_t1, c_t2, c_orph, c_iq, c_if, c_ec, c_bt, c_fp,
                                     m_p1c, m_t1, m_t2, m_orph, m_iq, (long long)m_if, (long long)m_ec, (long long)m_bt, (long long)m_fp);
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
            if (!g_core->ApplyAction(act)) {
                return tlac_common::mismatch(false, "txrelay_dos unknown action: %s", act);
            }
            return check_obs(*g_core, step_idx, act, false);
        },
        []() {
            if (tlac_common::is_bfs_shard()) cleanup_all();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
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

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
