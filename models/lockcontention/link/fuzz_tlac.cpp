#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <blockencodings.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <key.h>
#include <logging.h>
#define private public
#define protected public
#include <net.h>
#undef protected
#undef private
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <script/signingprovider.h>
#include <script/solver.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/fs.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <arpa/inet.h>
#include <atomic>
#include <chrono>
#include <functional>
#include <memory>
#include <optional>
#include <pthread.h>
#include <thread>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"lockcontention_fuzz_tlac"};
};

namespace {

std::atomic<bool> g_trace_on{false};
std::atomic<void*> g_cs_main_ptr{nullptr};
std::atomic<void*> g_mp_cs_ptr{nullptr};
std::atomic<void*> g_vnodes_ptr{nullptr};

std::atomic<int> g_cs_main_entries{0};
std::atomic<int> g_mp_cs_entries{0};
std::atomic<int> g_vnodes_entries{0};
std::atomic<int> g_order_viol{0};

thread_local int tl_cs_main_depth = 0;
thread_local int tl_mp_cs_depth = 0;
thread_local int tl_vnodes_depth = 0;

struct Worker {
    std::thread th;
    std::atomic<bool> waiting{false};
    std::atomic<bool> took{false};
    std::atomic<bool> done{false};
};

thread_local Worker* tl_worker = nullptr;

}

extern "C" int __real_pthread_mutex_lock(pthread_mutex_t* m);
extern "C" int __real_pthread_mutex_unlock(pthread_mutex_t* m);

extern "C" int __wrap_pthread_mutex_lock(pthread_mutex_t* m)
{
    const bool worker_cs_main{tl_worker && static_cast<void*>(m) == g_cs_main_ptr.load(std::memory_order_relaxed)};
    if (worker_cs_main) tl_worker->waiting.store(true);
    int rc = __real_pthread_mutex_lock(m);
    if (rc == 0 && worker_cs_main) tl_worker->took.store(true);
    if (rc == 0 && g_trace_on.load(std::memory_order_relaxed)) {
        void* p = static_cast<void*>(m);
        if (p == g_cs_main_ptr.load(std::memory_order_relaxed)) {
            if (tl_cs_main_depth == 0) {
                g_cs_main_entries.fetch_add(1, std::memory_order_relaxed);
                if (tl_mp_cs_depth > 0 || tl_vnodes_depth > 0) {
                    g_order_viol.fetch_add(1, std::memory_order_relaxed);
                }
            }
            ++tl_cs_main_depth;
        } else if (p == g_mp_cs_ptr.load(std::memory_order_relaxed)) {
            if (tl_mp_cs_depth == 0) {
                g_mp_cs_entries.fetch_add(1, std::memory_order_relaxed);
            }
            ++tl_mp_cs_depth;
        } else if (p == g_vnodes_ptr.load(std::memory_order_relaxed)) {
            if (tl_vnodes_depth == 0) {
                g_vnodes_entries.fetch_add(1, std::memory_order_relaxed);
            }
            ++tl_vnodes_depth;
        }
    }
    return rc;
}

extern "C" int __wrap_pthread_mutex_unlock(pthread_mutex_t* m)
{
    if (g_trace_on.load(std::memory_order_relaxed)) {
        void* p = static_cast<void*>(m);
        if (p == g_cs_main_ptr.load(std::memory_order_relaxed) && tl_cs_main_depth > 0) {
            --tl_cs_main_depth;
        } else if (p == g_mp_cs_ptr.load(std::memory_order_relaxed) && tl_mp_cs_depth > 0) {
            --tl_mp_cs_depth;
        } else if (p == g_vnodes_ptr.load(std::memory_order_relaxed) && tl_vnodes_depth > 0) {
            --tl_vnodes_depth;
        }
    }
    return __real_pthread_mutex_unlock(m);
}

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 20;

CService MakeV1(uint8_t a, uint8_t b, uint8_t c, uint8_t d)
{
    in_addr ip{};
    ip.s_addr = htonl((uint32_t(a) << 24) | (uint32_t(b) << 16) | (uint32_t(c) << 8) | uint32_t(d));
    return CService{CNetAddr{ip}, 8333};
}

CScript BuildMultisigWitnessScript(const CPubKey& pk_match, const CPubKey& pk_miss, int reps)
{
    CScript s;
    std::vector<unsigned char> v_match(pk_match.begin(), pk_match.end());
    std::vector<unsigned char> v_miss(pk_miss.begin(), pk_miss.end());
    for (int r = 0; r < reps; ++r) {
        s << OP_0 << OP_OVER << OP_1 << v_match << v_miss;
        s << OP_DUP << OP_2DUP << OP_3DUP << OP_3DUP << OP_3DUP << OP_3DUP << OP_3DUP;
        s << 20 << OP_CHECKMULTISIGVERIFY;
    }
    s << OP_DROP << OP_TRUE;
    return s;
}

TestOpts MakeRegimeOpts()
{
    std::string reg = tlac_common::env_str("TLAC_DOS_REGIME", "");
    if (reg == "default" || reg == "heavy") {
        return TestOpts{.extra_args = {"-nodebuglogfile", "-checkblockindex=0", "-checkmempool=0"}};
    }
    return TestOpts{};
}

struct Harness : TestChain100Setup {
    NetGroupManager ngm{NetGroupManager::NoAsmap()};
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* peer{nullptr};
    CScript p2pk;
    CKey aux_key;
    CScript multisig_wscript;
    CScript multisig_spk;
    std::vector<COutPoint> sigop_utxos;
    std::vector<CAmount> sigop_amounts;
    std::vector<CTransactionRef> tx_valid_batch;
    size_t tx_valid_cursor{0};
    uint32_t tx_iter_seq{1};
    std::string regime_mode;
    uint256 gbt_hash;
    std::vector<uint16_t> gbt_indexes;
    std::vector<CBlock> hdr_batch;
    int32_t peer_start_height{100};
    CTransactionRef tx_valid;
    CTransactionRef tx_orphan;
    CBlockHeader tip_hdr;
    uint256 tip_hash;
    NodeId next_id{0};
    int64_t now_sec{0};
    int cs_main_msgs{0};
    int mp_cs_msgs{0};
    int vnodes_msgs{0};
    int order_viol{0};
    uint32_t orph_seq{0};
    struct Job {
        std::unique_ptr<Worker> w;
        CNode* node;
        bool reap;
    };
    std::optional<Job> net_job;
    std::optional<Job> open_job;
    bool holding{false};
    std::string net_state{"run"};
    std::string open_state{"idle"};

    CMutableTransaction SignP2pkTx(const std::vector<std::pair<COutPoint, CAmount>>& ins,
                                   const std::vector<CTxOut>& outs) const
    {
        CMutableTransaction tx;
        tx.version = 2;
        for (const auto& [op, _] : ins) {
            tx.vin.emplace_back(op, CScript{}, CTxIn::MAX_SEQUENCE_NONFINAL);
        }
        tx.vout = outs;
        for (size_t i = 0; i < ins.size(); ++i) {
            uint256 sh = SignatureHash(p2pk, tx, i, SIGHASH_ALL, ins[i].second, SigVersion::BASE);
            std::vector<unsigned char> sig;
            if (!coinbaseKey.Sign(sh, sig)) std::abort();
            sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            tx.vin[i].scriptSig = CScript() << sig;
        }
        return tx;
    }

    CTransactionRef SignValidMultisigTx(size_t offset, size_t count, uint32_t locktime) const
    {
        CMutableTransaction tx;
        tx.version = 2;
        tx.nLockTime = locktime;
        CAmount total = 0;
        for (size_t i = 0; i < count; ++i) {
            tx.vin.emplace_back(sigop_utxos[offset + i], CScript{}, CTxIn::MAX_SEQUENCE_NONFINAL);
            total += sigop_amounts[offset + i];
        }
        CAmount fee = (count > 1) ? 500'000 : 10'000;
        tx.vout.emplace_back(total - fee, p2pk);
        std::vector<unsigned char> wscript_bytes(multisig_wscript.begin(), multisig_wscript.end());
        for (size_t i = 0; i < count; ++i) {
            uint256 sh = SignatureHash(multisig_wscript, tx, i, SIGHASH_ALL, sigop_amounts[offset + i], SigVersion::WITNESS_V0);
            std::vector<unsigned char> sig;
            if (!coinbaseKey.Sign(sh, sig)) std::abort();
            sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            tx.vin[i].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{sig, wscript_bytes}};
        }
        return MakeTransactionRef(tx);
    }

    Harness() : TestChain100Setup{ChainType::REGTEST, MakeRegimeOpts()}, regime_mode(tlac_common::env_str("TLAC_DOS_REGIME", ""))
    {
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        p2pk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        tx_valid = MakeTransactionRef(CreateValidMempoolTransaction(m_coinbase_txns[0], 0, 1, coinbaseKey, p2pk, 49 * COIN, false));
        tx_orphan = MakeTransactionRef(CreateValidMempoolTransaction(tx_valid, 0, 101, coinbaseKey, p2pk, 48 * COIN, false));

        if (regime_mode == "default" || regime_mode == "heavy") {
            LogInstance().DisableCategory(BCLog::ALL);
            const_cast<std::optional<int>&>(m_node.chainman->m_options.check_block_index) = 0;
            bool heavy = (regime_mode == "heavy");
            aux_key.MakeNewKey(true);
            multisig_wscript = BuildMultisigWitnessScript(coinbaseKey.GetPubKey(), aux_key.GetPubKey(), heavy ? 6 : 1);
            multisig_spk = GetScriptForDestination(WitnessV0ScriptHash(multisig_wscript));
            for (int i = 0; i < 20; ++i) {
                CreateAndProcessBlock({}, p2pk, false);
            }
            std::vector<CMutableTransaction> fund_sig;
            int cb_cnt = heavy ? 6 : 1;
            int per_cb = heavy ? 100 : 8;
            for (int c = 0; c < cb_cnt; ++c) {
                std::vector<CTxOut> outs;
                outs.reserve(per_cb);
                for (int j = 0; j < per_cb; ++j) outs.emplace_back(100'000, multisig_spk);
                auto tx = SignP2pkTx({{COutPoint(m_coinbase_txns[1 + c]->GetHash(), 0), m_coinbase_txns[1 + c]->vout[0].nValue}}, outs);
                Txid tid = tx.GetHash();
                for (uint32_t j = 0; j < static_cast<uint32_t>(per_cb); ++j) {
                    sigop_utxos.emplace_back(tid, j);
                    sigop_amounts.push_back(100'000);
                }
                fund_sig.push_back(std::move(tx));
            }
            CreateAndProcessBlock(fund_sig, p2pk, false);

            std::vector<CTxOut> ord_outs;
            ord_outs.reserve(200);
            for (int j = 0; j < 200; ++j) ord_outs.emplace_back(100'000, p2pk);
            auto t_ord = SignP2pkTx({{COutPoint(m_coinbase_txns[10]->GetHash(), 0), m_coinbase_txns[10]->vout[0].nValue}}, ord_outs);
            Txid ord_tid = t_ord.GetHash();
            CreateAndProcessBlock({t_ord}, p2pk, false);
            std::vector<CMutableTransaction> ord_txs;
            ord_txs.reserve(200);
            for (uint32_t j = 0; j < 200; ++j) {
                ord_txs.push_back(SignP2pkTx({{COutPoint(ord_tid, j), 100'000}}, {CTxOut(90'000, p2pk)}));
            }
            CBlock b_ord = CreateAndProcessBlock(ord_txs, p2pk, false);
            gbt_hash = b_ord.GetHash();
            gbt_indexes.reserve(201);
            for (uint16_t j = 0; j <= 200; ++j) gbt_indexes.push_back(j);
            for (int i = 0; i < 3; ++i) {
                CreateAndProcessBlock({}, p2pk, false);
            }
            if (m_node.validation_signals) {
                m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            {
                LOCK(cs_main);
                const CChain& ch = m_node.chainman->ActiveChain();
                CBlockIndex* tip = ch.Tip();
                tip_hdr = tip->GetBlockHeader();
                tip_hash = tip->GetBlockHash();
                peer_start_height = ch.Height();
                hdr_batch.clear();
                hdr_batch.push_back(CBlock{tip_hdr});
            }
        } else {
            {
                LOCK(cs_main);
                CBlockIndex* tip = m_node.chainman->ActiveChain().Tip();
                tip_hdr = tip->GetBlockHeader();
                tip_hash = tip->GetBlockHash();
                peer_start_height = m_node.chainman->ActiveChain().Height();
            }
            gbt_hash = tip_hash;
            gbt_indexes = {0};
            hdr_batch = {CBlock{tip_hdr}};
        }

        g_cs_main_ptr.store(cs_main.native_handle());
        g_mp_cs_ptr.store(m_node.mempool->cs.native_handle());
    }

    ~Harness()
    {
        g_trace_on.store(false);
        Teardown();
    }

    void ReleaseHold()
    {
        if (holding) {
            cs_main.unlock();
            holding = false;
        }
    }

    bool Settle(Job& j)
    {
        const auto deadline{std::chrono::steady_clock::now() + std::chrono::seconds{30}};
        while (!j.w->waiting.load() && !j.w->done.load() && std::chrono::steady_clock::now() < deadline) {
            std::this_thread::yield();
        }
        if (!j.w->done.load() && (holding || !j.w->waiting.load())) return false;
        j.w->th.join();
        if (j.w->took.load()) ++cs_main_msgs;
        if (j.reap) {
            delete j.node;
        } else {
            connman->AddTestNode(*j.node);
        }
        return true;
    }

    void DrainJobs()
    {
        ReleaseHold();
        for (auto* j : {&net_job, &open_job}) {
            if (*j) {
                (*j)->w->th.join();
                if ((*j)->reap) {
                    delete (*j)->node;
                } else {
                    connman->AddTestNode(*(*j)->node);
                }
                j->reset();
            }
        }
    }

    bool CsMainJob(std::optional<Job>& job, bool reap, ConnectionType type)
    {
        if (!job) {
            CAddress addr{MakeV1(100, 2, uint8_t(next_id >> 8), uint8_t(next_id)), SERVICES};
            CNode* n = new CNode{++next_id, nullptr, addr, 0, 0, CAddress{}, "", type, false, 0};
            if (reap) peerman->InitializeNode(*n, SERVICES);
            job = Job{std::make_unique<Worker>(), n, reap};
            Worker* w = job->w.get();
            PeerManager* pm = peerman.get();
            w->th = std::thread([w, pm, n, reap] {
                tl_worker = w;
                if (reap) {
                    pm->FinalizeNode(*n);
                } else {
                    pm->InitializeNode(*n, SERVICES);
                }
                tl_worker = nullptr;
                w->done.store(true);
            });
        }
        if (!Settle(*job)) return false;
        job.reset();
        return true;
    }

    void NetCsMain(bool reap)
    {
        net_state = CsMainJob(net_job, reap, ConnectionType::INBOUND) ? "run" : (reap ? "reap" : "accept");
    }

    void OpenCsMain()
    {
        open_state = CsMainJob(open_job, false, ConnectionType::OUTBOUND_FULL_RELAY) ? "idle" : "init";
    }

    void ValBegin()
    {
        cs_main.lock();
        holding = true;
    }

    void Teardown()
    {
        if (connman) DrainJobs();
        if (connman) {
            for (CNode* n : connman->TestNodes()) peerman->FinalizeNode(*n);
            connman->ClearTestNodes();
        }
        peer = nullptr;
        peerman.reset();
        connman.reset();
        addrman.reset();
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(m));
    }

    void DrainProcess(CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        DrainProcessLocked(n);
    }

    void DrainProcessLocked(CNode& n) EXCLUSIVE_LOCKS_REQUIRED(NetEventsInterface::g_msgproc_mutex)
    {
        for (int i = 0; i < 8; ++i) {
            n.fPauseSend = false;
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    void ClearCounters()
    {
        g_cs_main_entries.store(0);
        g_mp_cs_entries.store(0);
        g_vnodes_entries.store(0);
        g_order_viol.store(0);
        tl_cs_main_depth = 0;
        tl_mp_cs_depth = 0;
        tl_vnodes_depth = 0;
    }

    void Accumulate()
    {
        if (g_cs_main_entries.load() > 0) ++cs_main_msgs;
        if (g_mp_cs_entries.load() > 0) ++mp_cs_msgs;
        if (g_vnodes_entries.load() > 0) ++vnodes_msgs;
        order_viol += g_order_viol.load();
    }

    void Reset()
    {
        g_trace_on.store(false);
        Teardown();
        {
            LOCK2(cs_main, m_node.mempool->cs);
            std::vector<CTransactionRef> all;
            for (const auto& info : m_node.mempool->infoAll()) all.push_back(info.tx);
            for (const auto& tx : all) {
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
                }
            }
        }
        if (regime_mode == "default" || regime_mode == "heavy") {
            size_t cnt = (regime_mode == "heavy") ? 133 : 1;
            tx_valid_batch.clear();
            tx_valid_batch.reserve(4);
            for (size_t k = 0; k < 4; ++k) {
                tx_valid_batch.push_back(SignValidMultisigTx(k * cnt, cnt, ++tx_iter_seq));
            }
            tx_valid_cursor = 0;
        }
        now_sec = 1700000000;
        SetMockTime(std::chrono::seconds{now_sec});
        addrman = std::make_unique<AddrMan>(ngm, true, 0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *addrman, ngm, Params());
        g_vnodes_ptr.store(connman->m_nodes_mutex.native_handle());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        CAddress paddr{MakeV1(100, 1, 1, 1), SERVICES};
        peer = new CNode{++next_id, nullptr, paddr, 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0};
        peerman->InitializeNode(*peer, SERVICES);
        connman->AddTestNode(*peer);
        Deliver(*peer, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), now_sec,
                                    int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                    uint64_t{77}, std::string{"/lock/"}, peer_start_height, true));
        DrainProcess(*peer);
        Deliver(*peer, NetMsg::Make(NetMsgType::VERACK));
        DrainProcess(*peer);
        connman->FlushSendBuffer(*peer);
        cs_main_msgs = 0;
        mp_cs_msgs = 0;
        vnodes_msgs = 0;
        order_viol = 0;
        net_state = "run";
        open_state = "idle";
    }

    void RunMsg(CSerializedNetMsg&& m)
    {
        Deliver(*peer, std::move(m));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        ClearCounters();
        g_trace_on.store(true);
        DrainProcessLocked(*peer);
        g_trace_on.store(false);
        Accumulate();
    }

    void MsgPing()
    {
        RunMsg(NetMsg::Make(NetMsgType::PING, uint64_t{12345}));
    }

    void MsgTxValid()
    {
        if (!tx_valid_batch.empty()) {
            const CTransactionRef& tx = tx_valid_batch[tx_valid_cursor % tx_valid_batch.size()];
            ++tx_valid_cursor;
            RunMsg(NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
            if (!m_node.mempool->exists(tx->GetHash())) std::abort();
            return;
        }
        {
            LOCK2(cs_main, m_node.mempool->cs);
            if (m_node.mempool->exists(tx_valid->GetHash())) {
                m_node.mempool->removeRecursive(*tx_valid, MemPoolRemovalReason::REPLACED);
            }
        }
        RunMsg(NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_valid)));
    }

    void MsgTxOrphan()
    {
        CMutableTransaction m(*tx_orphan);
        m.nLockTime = ++orph_seq;
        CTransactionRef fresh = MakeTransactionRef(m);
        RunMsg(NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*fresh)));
    }

    void MsgHeaders()
    {
        RunMsg(NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdr_batch)));
    }

    void MsgGetBlockTxn()
    {
        BlockTransactionsRequest req;
        req.blockhash = gbt_hash;
        req.indexes = gbt_indexes;
        RunMsg(NetMsg::Make(NetMsgType::GETBLOCKTXN, req));
    }

    void RpcMempoolRead()
    {
        ClearCounters();
        g_trace_on.store(true);
        (void)m_node.mempool->size();
        g_trace_on.store(false);
        Accumulate();
    }

    void NetForEachNode()
    {
        ClearCounters();
        g_trace_on.store(true);
        size_t cnt = 0;
        connman->ForEachNode([&cnt](CNode*) { ++cnt; });
        g_trace_on.store(false);
        Accumulate();
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "MsgPing") == 0) {
            MsgPing();
        } else if (std::strcmp(act, "MsgTxValid") == 0) {
            MsgTxValid();
        } else if (std::strcmp(act, "MsgTxOrphan") == 0) {
            MsgTxOrphan();
        } else if (std::strcmp(act, "MsgHeaders") == 0) {
            MsgHeaders();
        } else if (std::strcmp(act, "MsgGetBlockTxn") == 0) {
            MsgGetBlockTxn();
        } else if (std::strcmp(act, "RpcMempoolRead") == 0) {
            RpcMempoolRead();
        } else if (std::strcmp(act, "NetForEachNode") == 0) {
            NetForEachNode();
        } else if (std::strcmp(act, "ValBegin") == 0) {
            ValBegin();
        } else if (std::strcmp(act, "ValDisk") == 0 || std::strcmp(act, "ValPublish") == 0 || std::strcmp(act, "ValMem") == 0) {
        } else if (std::strcmp(act, "ValEnd") == 0) {
            ReleaseHold();
        } else if (std::strcmp(act, "NetReapBlock") == 0 || std::strcmp(act, "NetReap") == 0) {
            NetCsMain(true);
        } else if (std::strcmp(act, "NetAcceptBlock") == 0 || std::strcmp(act, "NetAccept") == 0) {
            NetCsMain(false);
        } else if (std::strcmp(act, "OpenInitBlock") == 0 || std::strcmp(act, "OpenInit") == 0) {
            OpenCsMain();
        } else {
            return false;
        }
        return true;
    }
};

struct VarIdx {
    int orderViol{-1};
    int csMainCount{-1};
    int mpCsCount{-1};
    int vNodesCount{-1};
    int netState{-1};
    int openState{-1};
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
    tlac_common::global_tmp().ensure("lockcont_tlac");
    if (!g_core) g_core = new Harness();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.orderViol = tlac_common::var_index("orderViol");
    g_v.csMainCount = tlac_common::var_index("csMainCount");
    g_v.mpCsCount = tlac_common::var_index("mpCsCount");
    g_v.vNodesCount = tlac_common::var_index("vNodesCount");
    g_v.netState = tlac_common::var_index("netState");
    g_v.openState = tlac_common::var_index("openState");
}

bool check_obs(const Harness& h, size_t step, const char* act, bool abort_on_mismatch)
{
    bool m_ov = tlac_common::as_bool(tlac_common::cur_var(g_v.orderViol));
    int64_t m_cs = tlac_common::as_int(tlac_common::cur_var(g_v.csMainCount));
    int64_t m_mp = tlac_common::as_int(tlac_common::cur_var(g_v.mpCsCount));
    int64_t m_vn = tlac_common::as_int(tlac_common::cur_var(g_v.vNodesCount));
    const char* m_ns = tlac_common::as_cstr(tlac_common::cur_var(g_v.netState));
    const char* m_os = tlac_common::as_cstr(tlac_common::cur_var(g_v.openState));
    bool c_ov = h.order_viol > 0;
    if (c_ov != m_ov || h.cs_main_msgs != m_cs || h.mp_cs_msgs != m_mp ||
        h.vnodes_msgs != m_vn || h.net_state != m_ns || h.open_state != m_os) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "lockcontention mismatch step %zu (%s): got=(%d,%d,%d,%d,%s,%s) exp=(%d,%lld,%lld,%lld,%s,%s)",
            step, act, (int)c_ov, h.cs_main_msgs, h.mp_cs_msgs, h.vnodes_msgs,
            h.net_state.c_str(), h.open_state.c_str(),
            (int)m_ov, (long long)m_cs, (long long)m_mp, (long long)m_vn, m_ns, m_os);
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
            if (!g_core->ApplyAction(act)) return tlac_common::mismatch(false, "lockcontention unknown action: %s", act);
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
