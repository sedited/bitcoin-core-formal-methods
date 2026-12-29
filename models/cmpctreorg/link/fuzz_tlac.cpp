#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <blockencodings.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <script/solver.h>
#include <streams.h>
#include <sync.h>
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
    return std::string{"cmpctreorg_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr uint64_t CMPCT_NONCE{0x4242424242424242ULL};
constexpr size_t MAX_STEPS = 200;

struct CmpctBuilder : public CBlockHeaderAndShortTxIDs {
    CmpctBuilder(const CBlock& b, uint64_t n) : CBlockHeaderAndShortTxIDs(b, n) {}
    void Set(std::vector<uint64_t> sids, std::vector<PrefilledTransaction> pre)
    {
        shorttxids = std::move(sids);
        prefilledtxn = std::move(pre);
    }
};

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             const std::vector<CAmount>& out_vals, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    for (CAmount v : out_vals) {
        tx.vout.emplace_back(v, out_spk);
    }
    uint256 sighash = SignatureHash(parent->vout[out_idx].scriptPubKey, tx, 0, SIGHASH_ALL,
                                    parent->vout[out_idx].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

CTransactionRef MakeOrphanTx(unsigned char tag, const CScript& out_spk)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(1);
    uint256 missing_prev;
    missing_prev.begin()[0] = tag;
    missing_prev.begin()[1] = 0x55;
    tx.vin[0].prevout = COutPoint(Txid::FromUint256(missing_prev), 0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(10000, out_spk);
    return MakeTransactionRef(tx);
}

struct Observed {
    std::string tip;
    std::string a_state;
    bool t1_mp{false};
    bool t1r_mp{false};
    bool t2_mp{false};
    bool t3_mp{false};
    bool f1_orph{false};
    bool f2_orph{false};
    bool b1_hdr{false};
    bool b1_data{false};
    bool b2_hdr{false};
    bool b2_data{false};
    std::string b1_stage;
    bool b2_infl{false};
    bool bad_hdr{false};
    std::string bad_state;
    bool p1_disc{false};
    std::string last_msg;
    std::string last_res;
    bool b1_failed{false};
    bool b1_mut_drop{false};
    bool bad_mut_drop{false};
};

struct Harness : TestChain100Setup {
    CScript spk;
    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint32_t block_tag{1};

    CTransactionRef fund_tx;
    CTransactionRef tx_t1;
    CTransactionRef tx_t1_rbf;
    CTransactionRef tx_t2;
    CTransactionRef tx_t3;
    CTransactionRef tx_fill1;
    CTransactionRef tx_fill2;
    CTransactionRef tx_immature;

    CBlock blkA;
    CBlock blkB1;
    CBlock blkB2;
    CBlock blkBad;
    uint256 blkA_hash;
    uint256 blkB1_hash;
    uint256 blkB2_hash;
    uint256 blkBad_hash;

    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* p1{nullptr};
    bool p1_finalized{false};
    NodeId next_id{0};
    NodeSeconds now{};

    std::mutex log_mtx;
    std::vector<std::string> step_logs;
    std::vector<std::pair<std::string, std::vector<unsigned char>>> captured_out;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    std::string b1_stage{"none"};
    std::string last_msg{"none"};
    std::string last_res{"none"};
    bool b1_mut_drop{false};
    bool bad_mut_drop{false};

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = true, .setup_validation_interface = true}}
    {
        LogInstance().EnableCategory(BCLog::CMPCTBLOCK);
        LogInstance().EnableCategory(BCLog::VALIDATION);
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;

        spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CTransactionRef cb0 = m_coinbase_txns[0];
        fund_tx = MakeSignedTx(cb0, 0, spk, {10 * COIN, 10 * COIN, 10 * COIN, 10 * COIN}, coinbaseKey);
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }

        tx_t1 = MakeSignedTx(fund_tx, 0, spk, {10 * COIN - 10000}, coinbaseKey);
        tx_t1_rbf = MakeSignedTx(fund_tx, 0, spk, {10 * COIN - 50000}, coinbaseKey);
        tx_t2 = MakeSignedTx(fund_tx, 1, spk, {10 * COIN - 10000}, coinbaseKey);
        tx_t3 = MakeSignedTx(fund_tx, 2, spk, {10 * COIN - 10000}, coinbaseKey);
        tx_fill1 = MakeOrphanTx(0xa1, spk);
        tx_fill2 = MakeOrphanTx(0xb2, spk);
        CTransactionRef cb3 = m_coinbase_txns[3];
        tx_immature = MakeSignedTx(cb3, 0, spk, {cb3->vout[0].nValue - 10000}, coinbaseKey);

        m_node.peerman.reset();
    }

    ~Harness()
    {
        TeardownNet();
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
        CaptureMessage = [](const CAddress&, const std::string&, std::span<const unsigned char>, bool) {};
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        m_node.peerman.reset();
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        step_logs.clear();
        captured_out.clear();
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

    CBlock BuildBlock(const uint256& prev_hash, int height, uint32_t prev_time, uint32_t nbits,
                      const std::vector<CTransactionRef>& txns)
    {
        const auto& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = 0x20000000;
        block.hashPrevBlock = prev_hash;
        block.nTime = prev_time + 1;
        block.nBits = nbits;
        block.nNonce = 0;

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(height) << static_cast<int64_t>(block_tag++) << OP_0;
        cb.vout.emplace_back(GetBlockSubsidy(height, consensus), spk);

        block.vtx.push_back(MakeTransactionRef(cb));
        for (const auto& tx : txns) {
            block.vtx.push_back(tx);
        }
        block.hashMerkleRoot = BlockMerkleRoot(block);
        while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) {
            ++block.nNonce;
        }
        return block;
    }

    void BuildCandidateBlocks()
    {
        uint32_t base_time = 0;
        uint32_t nbits = 0;
        {
            LOCK(cs_main);
            base_time = std::max<uint32_t>(base_tip->GetMedianTimePast(), base_tip->GetBlockTime());
            nbits = base_tip->nBits;
        }
        blkA = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_t1_rbf, tx_t3});
        blkB1 = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_t1, tx_t2});
        blkB2 = BuildBlock(blkB1.GetHash(), base_tip->nHeight + 2, blkB1.nTime, nbits, {tx_t3});
        blkBad = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_immature});
        blkA_hash = blkA.GetHash();
        blkB1_hash = blkB1.GetHash();
        blkB2_hash = blkB2.GetHash();
        blkBad_hash = blkBad.GetHash();
    }

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& tx : {tx_t1, tx_t1_rbf, tx_t2, tx_t3, tx_immature}) {
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
        }
    }

    void TeardownNet()
    {
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (peerman && m_node.validation_signals) {
            m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        if (p1 && peerman && !p1_finalized) {
            peerman->FinalizeNode(*p1);
        }
        p1 = nullptr;
        p1_finalized = false;
        if (connman) {
            connman->ClearTestNodes();
        }
        peerman.reset();
        connman.reset();
    }

    void Deliver(CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(*p1);
        (void)connman->ReceiveMsgFrom(*p1, std::move(m));
    }

    void Drain()
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 16; ++i) {
                p1->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*p1)) break;
            }
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    std::string CaptureOutMsg()
    {
        std::vector<std::string> found;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& [mtype, data] : captured_out) {
            if (mtype == NetMsgType::GETBLOCKTXN) {
                BlockTransactionsRequest req;
                SpanReader ds{data};
                ds >> req;
                if (req.blockhash == blkB1_hash) {
                    if (req.indexes == std::vector<uint16_t>{1}) found.emplace_back("gbt_1");
                    else if (req.indexes == std::vector<uint16_t>{2}) found.emplace_back("gbt_2");
                    else if (req.indexes == std::vector<uint16_t>{1, 2}) found.emplace_back("gbt_12");
                    else found.emplace_back("gbt_other");
                } else if (req.blockhash == blkB2_hash && req.indexes == std::vector<uint16_t>{1}) {
                    found.emplace_back("gbt_b2_1");
                } else {
                    found.emplace_back("gbt_other");
                }
            } else if (mtype == NetMsgType::GETDATA) {
                std::vector<CInv> invs;
                SpanReader ds{data};
                ds >> invs;
                for (const auto& inv : invs) {
                    if (!inv.IsMsgCmpctBlk() && !inv.IsMsgBlk() && !inv.IsMsgWitnessBlk() && !inv.IsMsgFilteredBlk()) continue;
                    if (inv.hash == blkB1_hash && inv.IsMsgCmpctBlk()) found.emplace_back("gd_cmpct_b1");
                    else if (inv.hash == blkB1_hash && (inv.IsMsgBlk() || inv.IsMsgWitnessBlk())) found.emplace_back("gd_blk_b1");
                    else if (inv.hash == blkBad_hash && (inv.IsMsgBlk() || inv.IsMsgWitnessBlk())) found.emplace_back("gd_blk_bad");
                    else found.emplace_back("gd_other");
                }
            } else if (mtype == NetMsgType::GETHEADERS) {
                found.emplace_back("gh");
            }
        }
        if (found.empty()) return "none";
        std::string out = found[0];
        for (size_t i = 1; i < found.size(); ++i) out += "+" + found[i];
        return out;
    }

    void FlushMisbehavior()
    {
        if (!p1 || p1_finalized) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p1);
        }
        connman->FlushSendBuffer(*p1);
        if (p1->fDisconnect) {
            peerman->FinalizeNode(*p1);
            p1_finalized = true;
        }
    }

    void Reset()
    {
        TeardownNet();
        BlockValidationState state;
        for (const uint256& h : {blkA_hash, blkB1_hash, blkBad_hash}) {
            if (!h.IsNull()) {
                CBlockIndex* idx = nullptr;
                {
                    LOCK(cs_main);
                    idx = m_node.chainman->m_blockman.LookupBlockIndex(h);
                }
                if (idx != nullptr) {
                    m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
                }
            }
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        ClearMempool();
        BuildCandidateBlocks();

        uint32_t tip_time = 0;
        {
            LOCK(cs_main);
            tip_time = m_node.chainman->ActiveChain().Tip()->GetBlockTime();
        }
        now = NodeSeconds{std::chrono::seconds{tip_time + 600}};
        SetMockTime(now);
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
        CaptureMessage = [this](const CAddress&, const std::string& msg_type, std::span<const unsigned char> data, bool is_incoming) {
            if (is_incoming) return;
            std::lock_guard<std::mutex> lk(log_mtx);
            captured_out.emplace_back(msg_type, std::vector<unsigned char>(data.begin(), data.end()));
        };
        connman->SetCaptureMessages(true);
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        opts.max_extra_txs = 2;
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        m_node.validation_signals->RegisterValidationInterface(peerman.get());

        p1 = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "", ConnectionType::OUTBOUND_FULL_RELAY, false, 0};
        p1_finalized = false;
        peerman->InitializeNode(*p1, SERVICES);
        connman->AddTestNode(*p1);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p1);
        }
        Deliver(NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                             int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                             uint64_t{0}, std::string{"/test/"}, int32_t{0}, true));
        Drain();
        Deliver(NetMsg::Make(NetMsgType::VERACK));
        Drain();
        Deliver(NetMsg::Make(NetMsgType::SENDCMPCT, false, CMPCTBLOCKS_VERSION));
        Drain();
        p1->m_bip152_highbandwidth_to = true;
        FlushMisbehavior();
        ClearLogs();

        b1_stage = "none";
        last_msg = "none";
        last_res = "none";
        b1_mut_drop = false;
        bad_mut_drop = false;
    }

    bool IsHeightInFlight(int h) const
    {
        if (!p1 || p1->fDisconnect) return false;
        CNodeStateStats stats;
        if (!peerman->GetNodeStateStats(p1->GetId(), stats)) return false;
        return std::find(stats.vHeightInFlight.begin(), stats.vHeightInFlight.end(), h) != stats.vHeightInFlight.end();
    }

    bool BlockHasData(const uint256& h) const
    {
        LOCK(cs_main);
        const CBlockIndex* idx = m_node.chainman->m_blockman.LookupBlockIndex(h);
        return idx != nullptr && (idx->nStatus & BLOCK_HAVE_DATA) != 0;
    }

    void RefreshB1StageFromCore(bool b1_touched)
    {
        if (!IsHeightInFlight(base_tip->nHeight + 1) || BlockHasData(blkB1_hash)) {
            b1_stage = "none";
            return;
        }
        if (!b1_touched) return;
        if (last_msg == "gd_cmpct_b1") {
            b1_stage = "req_cmpct";
        } else if (last_msg == "gbt_1") {
            b1_stage = "need_1";
        } else if (last_msg == "gbt_2") {
            b1_stage = "need_2";
        } else if (last_msg == "gbt_12") {
            b1_stage = "need_12";
        } else if (last_msg == "gd_blk_b1") {
            if (LogHas("Block mutated:")) {
                b1_stage = "pb_null";
            } else if (LogHas("Initializing PartiallyDownloadedBlock") && !LogHas("Initialized PartiallyDownloadedBlock")) {
                b1_stage = "pb_dirty";
            } else {
                b1_stage = "req_blk";
            }
        } else if (b1_stage == "none") {
            b1_stage = "inflight_unknown";
        }
    }

    void SendTx(const CTransactionRef& tx, const std::string& res_tag)
    {
        ClearLogs();
        Deliver(NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(false);
        last_res = res_tag;
    }

    void ConnectBlockA()
    {
        ClearLogs();
        auto pblk = std::make_shared<const CBlock>(blkA);
        if (!m_node.chainman->ProcessNewBlock(pblk, true, true, nullptr)) std::abort();
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        last_msg = "none";
        RefreshB1StageFromCore(false);
        last_res = "blkA";
    }

    void DisconnectBlockA()
    {
        ClearLogs();
        CBlockIndex* idx = nullptr;
        {
            LOCK(cs_main);
            idx = m_node.chainman->m_blockman.LookupBlockIndex(blkA_hash);
        }
        BlockValidationState state;
        if (idx != nullptr) {
            m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        last_msg = "none";
        RefreshB1StageFromCore(false);
        last_res = "discA";
    }

    void RecvHeadersB1()
    {
        ClearLogs();
        CBlock hdr;
        static_cast<CBlockHeader&>(hdr) = static_cast<const CBlockHeader&>(blkB1);
        std::vector<CBlock> hdrs{hdr};
        Deliver(NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "hdr_b1";
    }

    void RecvCmpctB1()
    {
        ClearLogs();
        CBlockHeaderAndShortTxIDs cmpct{blkB1, CMPCT_NONCE};
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        if (BlockHasData(blkB1_hash)) {
            last_res = "recon_0";
        } else if (last_msg == "gd_blk_b1") {
            last_res = "eq_fb";
        } else {
            last_res = "gbt_b1";
        }
    }

    void RecvCmpctB1Unsol()
    {
        ClearLogs();
        CBlockHeaderAndShortTxIDs cmpct{blkB1, CMPCT_NONCE};
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "cmpct_hdr";
    }

    void RecvCmpctB1Dup()
    {
        ClearLogs();
        CmpctBuilder cmpct{blkB1, CMPCT_NONCE};
        uint64_t sid1 = cmpct.GetShortID(tx_t1->GetWitnessHash());
        cmpct.Set({sid1, sid1}, {{0, blkB1.vtx[0]}});
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "init_fail";
    }

    void RecvCmpctB1Inv()
    {
        ClearLogs();
        CmpctBuilder cmpct{blkB1, CMPCT_NONCE};
        uint64_t sid1 = cmpct.GetShortID(tx_t1->GetWitnessHash());
        cmpct.Set({sid1}, {{10, blkB1.vtx[0]}});
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "inv_cmpct";
    }

    void RecvBlockTxnB1()
    {
        ClearLogs();
        BlockTransactions resp;
        resp.blockhash = blkB1_hash;
        if (b1_stage == "need_1") {
            resp.txn = {tx_t1};
        } else if (b1_stage == "need_2") {
            resp.txn = {tx_t2};
        } else {
            resp.txn = {tx_t1, tx_t2};
        }
        Deliver(NetMsg::Make(NetMsgType::BLOCKTXN, resp));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "blk_ok";
    }

    void RecvBlockTxnB1Mut()
    {
        ClearLogs();
        BlockTransactions resp;
        resp.blockhash = blkB1_hash;
        if (b1_stage == "need_1" || b1_stage == "need_2") {
            resp.txn = {tx_t1_rbf};
        } else {
            resp.txn = {tx_t1_rbf, tx_t2};
        }
        Deliver(NetMsg::Make(NetMsgType::BLOCKTXN, resp));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        if (LogHas("Block mutated:")) {
            b1_mut_drop = true;
        }
        if (LogHas("block we weren't expecting")) {
            last_res = "unexp_txn";
        } else if (LogHas("sent compact block transactions multiple times")) {
            last_res = "multi_txn";
        } else {
            last_res = "fill_fail";
        }
    }

    void RecvBlockTxnB1Inv()
    {
        ClearLogs();
        BlockTransactions resp;
        resp.blockhash = blkB1_hash;
        Deliver(NetMsg::Make(NetMsgType::BLOCKTXN, resp));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "inv_txn";
    }

    void RecvBlockB1()
    {
        ClearLogs();
        Deliver(NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blkB1)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(true);
        last_res = "blk_ok";
    }

    void RecvBlockB1Mut()
    {
        ClearLogs();
        CBlock mut_blk = blkB1;
        mut_blk.vtx[1] = tx_t1_rbf;
        Deliver(NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(mut_blk)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        if (LogHas("Block mutated:")) {
            b1_mut_drop = true;
        }
        RefreshB1StageFromCore(true);
        last_res = "blk_mut";
    }

    void RecvCmpctB2()
    {
        ClearLogs();
        CBlockHeaderAndShortTxIDs cmpct{blkB2, CMPCT_NONCE};
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(false);
        last_res = BlockHasData(blkB2_hash) ? "recon_0" : "gbt_b2";
    }

    void RecvBlockTxnB2()
    {
        ClearLogs();
        BlockTransactions resp;
        resp.blockhash = blkB2_hash;
        resp.txn = {tx_t3};
        Deliver(NetMsg::Make(NetMsgType::BLOCKTXN, resp));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        RefreshB1StageFromCore(false);
        last_res = "blk_ok";
    }

    void RecvCmpctBad()
    {
        ClearLogs();
        CmpctBuilder cmpct{blkBad, CMPCT_NONCE};
        cmpct.Set({}, {{0, blkBad.vtx[0]}, {0, blkBad.vtx[1]}});
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        last_res = "bad_cmpct";
    }

    void RecvCmpctBadDup()
    {
        ClearLogs();
        CmpctBuilder cmpct{blkBad, CMPCT_NONCE};
        uint64_t sid = cmpct.GetShortID(tx_immature->GetWitnessHash());
        cmpct.Set({sid, sid}, {{0, blkBad.vtx[0]}});
        Deliver(NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        last_res = "init_fail";
    }

    void RecvBlockBad()
    {
        ClearLogs();
        Deliver(NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blkBad)));
        Drain();
        FlushMisbehavior();
        last_msg = CaptureOutMsg();
        last_res = "bad_blk";
    }

    void RecvBlockBadMut()
    {
        ClearLogs();
        CBlock mut_blk = blkBad;
        mut_blk.vtx[1] = tx_t1_rbf;
        Deliver(NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(mut_blk)));
        Drain();
        FlushMisbehavior();
        if (LogHas("Block mutated:")) {
            bad_mut_drop = true;
        }
        last_msg = CaptureOutMsg();
        last_res = "blk_mut";
    }

    Observed Observe()
    {
        Observed o;
        o.tip = "unknown";
        o.a_state = "none";
        bool bad_failed = false;
        bool bad_hdr = false;
        {
            LOCK(cs_main);
            uint256 h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
            if (h == base_hash) o.tip = "base";
            else if (h == blkA_hash) o.tip = "blkA";
            else if (h == blkB1_hash) o.tip = "blkB1";
            else if (h == blkB2_hash) o.tip = "blkB2";

            const CBlockIndex* ia = m_node.chainman->m_blockman.LookupBlockIndex(blkA_hash);
            if (ia != nullptr) {
                o.a_state = (ia->nStatus & BLOCK_FAILED_VALID) ? "invalid" : "active";
            }
            const CBlockIndex* ib1 = m_node.chainman->m_blockman.LookupBlockIndex(blkB1_hash);
            if (ib1 != nullptr) {
                o.b1_hdr = true;
                o.b1_data = (ib1->nStatus & BLOCK_HAVE_DATA) != 0;
                o.b1_failed = (ib1->nStatus & BLOCK_FAILED_VALID) != 0;
            }
            const CBlockIndex* ib2 = m_node.chainman->m_blockman.LookupBlockIndex(blkB2_hash);
            if (ib2 != nullptr) {
                o.b2_hdr = true;
                o.b2_data = (ib2->nStatus & BLOCK_HAVE_DATA) != 0;
            }
            const CBlockIndex* ibad = m_node.chainman->m_blockman.LookupBlockIndex(blkBad_hash);
            if (ibad != nullptr) {
                bad_hdr = true;
                bad_failed = (ibad->nStatus & BLOCK_FAILED_VALID) != 0;
            }
        }
        o.bad_hdr = bad_hdr;
        o.b1_mut_drop = b1_mut_drop;
        o.bad_mut_drop = bad_mut_drop;
        o.t1_mp = m_node.mempool->exists(tx_t1->GetHash());
        o.t1r_mp = m_node.mempool->exists(tx_t1_rbf->GetHash());
        o.t2_mp = m_node.mempool->exists(tx_t2->GetHash());
        o.t3_mp = m_node.mempool->exists(tx_t3->GetHash());

        for (const auto& info : peerman->GetOrphanTransactions()) {
            if (info.tx->GetWitnessHash() == tx_fill1->GetWitnessHash()) o.f1_orph = true;
            if (info.tx->GetWitnessHash() == tx_fill2->GetWitnessHash()) o.f2_orph = true;
        }

        o.b1_stage = b1_stage;
        o.b2_infl = IsHeightInFlight(base_tip->nHeight + 2);
        o.bad_state = "none";
        if (bad_failed) {
            o.bad_state = "failed";
        } else if (bad_hdr && IsHeightInFlight(base_tip->nHeight + 1)) {
            o.bad_state = "inflight";
        }
        o.p1_disc = (p1 == nullptr || p1->fDisconnect.load());
        o.last_msg = last_msg;
        o.last_res = last_res;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "SubmitT1") == 0) { SendTx(tx_t1, "mp_ok"); return true; }
        if (std::strcmp(act, "SubmitT1Rbf") == 0) { SendTx(tx_t1_rbf, "rbf_ok"); return true; }
        if (std::strcmp(act, "SubmitT2") == 0) { SendTx(tx_t2, "mp_ok"); return true; }
        if (std::strcmp(act, "SubmitT3") == 0) { SendTx(tx_t3, "mp_ok"); return true; }
        if (std::strcmp(act, "PushExtra1") == 0) { SendTx(tx_fill1, "orph_ok"); return true; }
        if (std::strcmp(act, "PushExtra2") == 0) { SendTx(tx_fill2, "orph_ok"); return true; }
        if (std::strcmp(act, "ConnectBlockA") == 0) { ConnectBlockA(); return true; }
        if (std::strcmp(act, "DisconnectBlockA") == 0) { DisconnectBlockA(); return true; }
        if (std::strcmp(act, "RecvHeadersB1") == 0) { RecvHeadersB1(); return true; }
        if (std::strcmp(act, "RecvCmpctB1") == 0) { RecvCmpctB1(); return true; }
        if (std::strcmp(act, "RecvCmpctB1Unsol") == 0) { RecvCmpctB1Unsol(); return true; }
        if (std::strcmp(act, "RecvCmpctB1Dup") == 0) { RecvCmpctB1Dup(); return true; }
        if (std::strcmp(act, "RecvCmpctB1Inv") == 0) { RecvCmpctB1Inv(); return true; }
        if (std::strcmp(act, "RecvBlockTxnB1") == 0) { RecvBlockTxnB1(); return true; }
        if (std::strcmp(act, "RecvBlockTxnB1Mut") == 0) { RecvBlockTxnB1Mut(); return true; }
        if (std::strcmp(act, "RecvBlockTxnB1Inv") == 0) { RecvBlockTxnB1Inv(); return true; }
        if (std::strcmp(act, "RecvBlockB1") == 0) { RecvBlockB1(); return true; }
        if (std::strcmp(act, "RecvBlockB1Mut") == 0) { RecvBlockB1Mut(); return true; }
        if (std::strcmp(act, "RecvCmpctB2") == 0) { RecvCmpctB2(); return true; }
        if (std::strcmp(act, "RecvBlockTxnB2") == 0) { RecvBlockTxnB2(); return true; }
        if (std::strcmp(act, "RecvCmpctBad") == 0) { RecvCmpctBad(); return true; }
        if (std::strcmp(act, "RecvCmpctBadDup") == 0) { RecvCmpctBadDup(); return true; }
        if (std::strcmp(act, "RecvBlockBad") == 0) { RecvBlockBad(); return true; }
        if (std::strcmp(act, "RecvBlockBadMut") == 0) { RecvBlockBadMut(); return true; }
        return false;
    }
};

struct VarIdx {
    int tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph;
    int b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, badHdr, badState, p1Disc, lastMsg, lastRes;
    int b1Failed, b1MutDrop, badMutDrop;
};

Harness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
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

void reset_harness()
{
    if (!g_core || ++g_reset_count >= HARNESS_REFRESH_PERIOD) {
        delete g_core;
        g_core = nullptr;
        tlac_common::global_tmp().ensure("cmpctreorg_tlac");
        g_core = new Harness();
        g_reset_count = 0;
    }
    g_core->Reset();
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
    g_v.tip = tlac_common::var_index("tip");
    g_v.aState = tlac_common::var_index("aState");
    g_v.t1InMp = tlac_common::var_index("t1InMp");
    g_v.t1RbfInMp = tlac_common::var_index("t1RbfInMp");
    g_v.t2InMp = tlac_common::var_index("t2InMp");
    g_v.t3InMp = tlac_common::var_index("t3InMp");
    g_v.f1InOrph = tlac_common::var_index("f1InOrph");
    g_v.f2InOrph = tlac_common::var_index("f2InOrph");
    g_v.b1Hdr = tlac_common::var_index("b1Hdr");
    g_v.b1Data = tlac_common::var_index("b1Data");
    g_v.b2Hdr = tlac_common::var_index("b2Hdr");
    g_v.b2Data = tlac_common::var_index("b2Data");
    g_v.b1Stage = tlac_common::var_index("b1Stage");
    g_v.b2InFl = tlac_common::var_index("b2InFl");
    g_v.badHdr = tlac_common::var_index("badHdr");
    g_v.badState = tlac_common::var_index("badState");
    g_v.p1Disc = tlac_common::var_index("p1Disc");
    g_v.lastMsg = tlac_common::var_index("lastMsg");
    g_v.lastRes = tlac_common::var_index("lastRes");
    g_v.b1Failed = tlac_common::var_index("b1Failed");
    g_v.b1MutDrop = tlac_common::var_index("b1MutDrop");
    g_v.badMutDrop = tlac_common::var_index("badMutDrop");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 64> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    std::string m_a = tlac_common::as_str(vs[g_v.aState]);
    bool m_t1 = tlac_common::as_bool(vs[g_v.t1InMp]);
    bool m_t1r = tlac_common::as_bool(vs[g_v.t1RbfInMp]);
    bool m_t2 = tlac_common::as_bool(vs[g_v.t2InMp]);
    bool m_t3 = tlac_common::as_bool(vs[g_v.t3InMp]);
    bool m_f1 = tlac_common::as_bool(vs[g_v.f1InOrph]);
    bool m_f2 = tlac_common::as_bool(vs[g_v.f2InOrph]);
    bool m_b1h = tlac_common::as_bool(vs[g_v.b1Hdr]);
    bool m_b1d = tlac_common::as_bool(vs[g_v.b1Data]);
    bool m_b2h = tlac_common::as_bool(vs[g_v.b2Hdr]);
    bool m_b2d = tlac_common::as_bool(vs[g_v.b2Data]);
    std::string m_b1s = tlac_common::as_str(vs[g_v.b1Stage]);
    bool m_b2i = tlac_common::as_bool(vs[g_v.b2InFl]);
    bool m_badh = tlac_common::as_bool(vs[g_v.badHdr]);
    std::string m_bad = tlac_common::as_str(vs[g_v.badState]);
    bool m_disc = tlac_common::as_bool(vs[g_v.p1Disc]);
    std::string m_msg = tlac_common::as_str(vs[g_v.lastMsg]);
    std::string m_res = tlac_common::as_str(vs[g_v.lastRes]);
    bool m_b1f = tlac_common::as_bool(vs[g_v.b1Failed]);
    bool m_b1m = tlac_common::as_bool(vs[g_v.b1MutDrop]);
    bool m_badm = tlac_common::as_bool(vs[g_v.badMutDrop]);

    if (m_tip != c.tip || m_a != c.a_state || m_t1 != c.t1_mp || m_t1r != c.t1r_mp ||
        m_t2 != c.t2_mp || m_t3 != c.t3_mp || m_f1 != c.f1_orph || m_f2 != c.f2_orph ||
        m_b1h != c.b1_hdr || m_b1d != c.b1_data || m_b2h != c.b2_hdr || m_b2d != c.b2_data ||
        m_b1s != c.b1_stage || m_b2i != c.b2_infl || m_badh != c.bad_hdr || m_bad != c.bad_state ||
        m_disc != c.p1_disc || m_msg != c.last_msg || m_res != c.last_res ||
        m_b1f != c.b1_failed || m_b1m != c.b1_mut_drop || m_badm != c.bad_mut_drop) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "cmpctreorg step %zu (%s): mismatch "
            "model=(tip=%s a=%s mp=%d%d%d%d orph=%d%d b1=%d%d/%s/f%d/m%d b2=%d%d%d bad=%d/%s/m%d disc=%d msg=%s res=%s) "
            "core=(tip=%s a=%s mp=%d%d%d%d orph=%d%d b1=%d%d/%s/f%d/m%d b2=%d%d%d bad=%d/%s/m%d disc=%d msg=%s res=%s)",
            step, act,
            m_tip.c_str(), m_a.c_str(), (int)m_t1, (int)m_t1r, (int)m_t2, (int)m_t3,
            (int)m_f1, (int)m_f2, (int)m_b1h, (int)m_b1d, m_b1s.c_str(), (int)m_b1f, (int)m_b1m,
            (int)m_b2h, (int)m_b2d, (int)m_b2i, (int)m_badh, m_bad.c_str(), (int)m_badm,
            (int)m_disc, m_msg.c_str(), m_res.c_str(),
            c.tip.c_str(), c.a_state.c_str(), (int)c.t1_mp, (int)c.t1r_mp, (int)c.t2_mp, (int)c.t3_mp,
            (int)c.f1_orph, (int)c.f2_orph, (int)c.b1_hdr, (int)c.b1_data, c.b1_stage.c_str(), (int)c.b1_failed, (int)c.b1_mut_drop,
            (int)c.b2_hdr, (int)c.b2_data, (int)c.b2_infl, (int)c.bad_hdr, c.bad_state.c_str(), (int)c.bad_mut_drop,
            (int)c.p1_disc, c.last_msg.c_str(), c.last_res.c_str());
    }
    return true;
}

int run_bfs_mode()
{
    return tlac_common::run_bfs(
        [](size_t) {
            reset_harness();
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
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            reset_harness();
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
