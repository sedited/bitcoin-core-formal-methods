#include "../../../tools/fuzz_tlac_common.h"

#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/types.h>
#include <node/txdownloadman.h>
#include <policy/packages.h>
#include <policy/truc_policy.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <script/solver.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"reorgmempool_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 60;

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             const std::vector<CAmount>& out_vals, int32_t version, const CKey& key,
                             uint32_t locktime = 0, uint32_t seq = CTxIn::MAX_SEQUENCE_NONFINAL)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = locktime;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = seq;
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

CTransactionRef MakeConflictingOrphanTx(const CTransactionRef& parent, uint32_t out_idx,
                                        const CScript& out_spk, CAmount out_val, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(2);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    uint256 missing_hash;
    missing_hash.begin()[0] = 0xde;
    missing_hash.begin()[1] = 0xad;
    tx.vin[1].prevout = COutPoint(Txid::FromUint256(missing_hash), 0);
    tx.vin[1].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(out_val, out_spk);
    uint256 sighash = SignatureHash(parent->vout[out_idx].scriptPubKey, tx, 0, SIGHASH_ALL,
                                    parent->vout[out_idx].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

constexpr NodeId PEER{1};

struct TxDownloadListener final : public CValidationInterface {
    std::mutex mtx;
    node::TxDownloadManager* txdl{nullptr};
    ChainstateManager* chainman{nullptr};

    void BlockConnected(const kernel::ChainstateRole& role, const std::shared_ptr<const CBlock>& pblock, const CBlockIndex*) override
    {
        if (role.historical || chainman->IsInitialBlockDownload()) return;
        std::lock_guard<std::mutex> lock(mtx);
        if (txdl) txdl->BlockConnected(pblock);
    }

    void BlockDisconnected(const std::shared_ptr<const CBlock>&, const CBlockIndex*) override
    {
        std::lock_guard<std::mutex> lock(mtx);
        if (txdl) txdl->BlockDisconnected();
    }

    void ActiveTipChange(const CBlockIndex&, bool is_ibd) override
    {
        if (is_ibd) return;
        std::lock_guard<std::mutex> lock(mtx);
        if (txdl) txdl->ActiveTipChange();
    }
};

struct Observed {
    std::string tip;
    bool pInMp{false};
    bool c1InMp{false};
    bool c2InMp{false};
    bool c3InMp{false};
    bool cSibInMp{false};
    bool cLtInMp{false};
    bool tCbInMp{false};
    bool tLtInMp{false};
    bool c1Orph{false};
    bool c1Recons{false};
    bool oConfOrph{false};
    int64_t pClusterSz{0};
    std::string lastRes;
};

struct Harness : TestChain100Setup {
    std::unique_ptr<node::TxDownloadManager> txdl;
    TxDownloadListener listener;
    CScript spk;
    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint256 blkA_hash;
    uint256 fork_empty_hash;
    uint256 fork_conf_hash;
    CBlockIndex* blkA_idx{nullptr};
    CBlockIndex* fork_empty_b1_idx{nullptr};
    CBlockIndex* fork_conf_b1_idx{nullptr};
    uint32_t block_tag{1};

    CTransactionRef fund_tx;
    CTransactionRef tx_p;
    CTransactionRef tx_c1;
    CTransactionRef tx_c2;
    CTransactionRef tx_c3;
    CTransactionRef tx_csib;
    CTransactionRef tx_clt;
    CTransactionRef tx_p_alt;
    CTransactionRef tx_o_conf;
    CTransactionRef tx_cb;
    CTransactionRef tx_lt;

    std::string last_res{"none"};

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{.extra_args = {"-limitclustercount=3", "-nodebuglogfile"}, .setup_net = false, .setup_validation_interface = true}}
    {
        spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CTransactionRef cb0 = m_coinbase_txns[0];
        fund_tx = MakeSignedTx(cb0, 0, spk, {20 * COIN, 20 * COIN}, 2, coinbaseKey);

        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }

        tx_p = MakeSignedTx(fund_tx, 0, spk, {4 * COIN, 4 * COIN, 4 * COIN, 4 * COIN, 4 * COIN}, TRUC_VERSION, coinbaseKey);
        tx_c1 = MakeSignedTx(tx_p, 0, spk, {4 * COIN - 30000}, TRUC_VERSION, coinbaseKey);
        tx_c2 = MakeSignedTx(tx_p, 1, spk, {4 * COIN - 20000}, TRUC_VERSION, coinbaseKey);
        tx_c3 = MakeSignedTx(tx_p, 2, spk, {4 * COIN - 5000}, TRUC_VERSION, coinbaseKey);
        tx_csib = MakeSignedTx(tx_p, 3, spk, {4 * COIN - 100000}, TRUC_VERSION, coinbaseKey);
        tx_clt = MakeSignedTx(tx_p, 4, spk, {4 * COIN - 80000}, TRUC_VERSION, coinbaseKey, 102, CTxIn::MAX_SEQUENCE_NONFINAL);
        tx_p_alt = MakeSignedTx(fund_tx, 0, spk, {20 * COIN - 10000}, 2, coinbaseKey);
        tx_o_conf = MakeConflictingOrphanTx(fund_tx, 0, spk, 10 * COIN, coinbaseKey);

        CTransactionRef cb2 = m_coinbase_txns[2];
        tx_cb = MakeSignedTx(cb2, 0, spk, {cb2->vout[0].nValue - 10000}, 2, coinbaseKey);
        tx_lt = MakeSignedTx(fund_tx, 1, spk, {20 * COIN - 10000}, 2, coinbaseKey, 102, CTxIn::MAX_SEQUENCE_NONFINAL);

        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }
        listener.chainman = m_node.chainman.get();
        NewTxDownload();
        m_node.validation_signals->RegisterValidationInterface(&listener);
    }

    ~Harness()
    {
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
            m_node.validation_signals->UnregisterValidationInterface(&listener);
        }
    }

    CBlock BuildBlockOn(const CBlockIndex* parent, const std::vector<CTransactionRef>& txns)
    {
        const auto& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = parent->nVersion;
        block.hashPrevBlock = parent->GetBlockHash();
        block.nTime = std::max(parent->GetMedianTimePast() + 1, static_cast<int64_t>(parent->nTime) + 1);
        block.nBits = parent->nBits;
        block.nNonce = 0;

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(parent->nHeight + 1)
                                        << static_cast<int64_t>(block_tag++) << OP_0;
        cb.vout.emplace_back(GetBlockSubsidy(parent->nHeight + 1, consensus), spk);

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

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& tx : {tx_clt, tx_csib, tx_c3, tx_c2, tx_c1, tx_p, tx_p_alt, tx_cb, tx_lt}) {
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
        }
    }

    void NewTxDownload()
    {
        std::lock_guard<std::mutex> lock(listener.mtx);
        txdl = std::make_unique<node::TxDownloadManager>(node::TxDownloadOptions{*m_node.mempool, true});
        txdl->ConnectedPeer(PEER, node::TxDownloadConnectionInfo{.m_preferred = true, .m_relay_permissions = false, .m_wtxid_relay = true});
        listener.txdl = txdl.get();
    }

    bool OrphanFromPeer(const CTransactionRef& tx)
    {
        std::lock_guard<std::mutex> lock(listener.mtx);
        for (const auto& info : txdl->GetOrphanTransactions()) {
            if (info.tx->GetWitnessHash() == tx->GetWitnessHash() && info.announcers.contains(PEER)) return true;
        }
        return false;
    }

    std::optional<node::PackageToValidate> PeerTxResult(const CTransactionRef& tx, const MempoolAcceptResult& res, bool first_time_failure)
        EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        std::lock_guard<std::mutex> lock(listener.mtx);
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            txdl->MempoolAcceptedTx(tx);
            return std::nullopt;
        }
        return txdl->MempoolRejectedTx(tx, res.m_state, PEER, first_time_failure).m_package_to_validate;
    }

    PackageMempoolAcceptResult PeerPackage(const node::PackageToValidate& pkg) EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        auto pres = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, pkg.m_txns, false, std::nullopt);
        std::lock_guard<std::mutex> lock(listener.mtx);
        if (pres.m_state.IsInvalid()) txdl->MempoolRejectedPackage(pkg.m_txns);
        for (auto it = pkg.m_txns.rbegin(); it != pkg.m_txns.rend(); ++it) {
            const auto r = pres.m_tx_results.find((*it)->GetWitnessHash());
            if (r == pres.m_tx_results.end()) continue;
            if (r->second.m_result_type == MempoolAcceptResult::ResultType::VALID) {
                txdl->MempoolAcceptedTx(*it);
            } else if (r->second.m_result_type == MempoolAcceptResult::ResultType::INVALID &&
                       r->second.m_state.GetResult() != TxValidationResult::TX_RECONSIDERABLE) {
                txdl->MempoolRejectedTx(*it, r->second.m_state, PEER, false);
            }
        }
        return pres;
    }

    bool IsFailed(CBlockIndex* idx)
    {
        if (!idx) return true;
        LOCK(cs_main);
        return (idx->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) != 0;
    }

    void Reset()
    {
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        BlockValidationState state;
        for (CBlockIndex* idx : {blkA_idx, fork_empty_b1_idx, fork_conf_b1_idx}) {
            if (idx != nullptr && !IsFailed(idx)) {
                m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
            }
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            if (m_node.chainman->ActiveChain().Tip()->GetBlockHash() != base_hash) std::abort();
        }
        ClearMempool();
        NewTxDownload();
        last_res = "none";
    }

    std::string ClassifyTxSubmit(const MempoolAcceptResult& res)
    {
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            return res.m_replaced_transactions.empty() ? "mp_ok" : "sib_evict";
        }
        const auto r = res.m_state.GetResult();
        if (r == TxValidationResult::TX_RECONSIDERABLE) return "rbf_fail";
        if (r == TxValidationResult::TX_MEMPOOL_POLICY && res.m_state.GetRejectReason() == "TRUC-violation") {
            return "truc_reject";
        }
        if (r == TxValidationResult::TX_PREMATURE_SPEND && res.m_state.GetRejectReason() == "non-final") {
            return "nonfinal_reject";
        }
        if (r == TxValidationResult::TX_PREMATURE_SPEND &&
            res.m_state.GetRejectReason() == "bad-txns-premature-spend-of-coinbase") {
            return "immature_reject";
        }
        return "unexpected:" + res.m_state.GetRejectReason();
    }

    void SubmitPeerTx(const CTransactionRef& tx)
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx, GetTime(), false, false);
        auto pkg = PeerTxResult(tx, res, true);
        if (res.m_state.GetResult() == TxValidationResult::TX_MISSING_INPUTS) {
            last_res = OrphanFromPeer(tx) ? "orphan" : "unexpected:orphan_dropped";
        } else if (pkg) {
            last_res = PeerPackage(*pkg).m_state.IsValid() ? "pkg_ok" : "truc_reject";
        } else if (tx == tx_p && res.m_result_type != MempoolAcceptResult::ResultType::VALID) {
            last_res = "solo_fail";
        } else if (tx == tx_p) {
            last_res = "pkg_ok";
        } else {
            last_res = ClassifyTxSubmit(res);
        }
    }

    void SubmitChildDirect(const CTransactionRef& tx)
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx, GetTime(), false, false);
        last_res = ClassifyTxSubmit(res);
    }

    void MineBlockA()
    {
        if (!blkA_idx) {
            CBlock blkA = BuildBlockOn(base_tip, {tx_p});
            auto pblk = std::make_shared<const CBlock>(blkA);
            if (!m_node.chainman->ProcessNewBlock(pblk, true, true, nullptr)) std::abort();
            {
                LOCK(cs_main);
                blkA_hash = blkA.GetHash();
                blkA_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkA_hash);
            }
        } else {
            {
                LOCK(cs_main);
                m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(blkA_idx);
                m_node.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        last_res = "blkA";
    }

    void DisconnectBlockA()
    {
        BlockValidationState state;
        m_node.chainman->ActiveChainstate().InvalidateBlock(state, blkA_idx);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        last_res = "discA";
    }

    void ReorgToEmptyFork()
    {
        if (!fork_empty_b1_idx) {
            CBlock b1 = BuildBlockOn(base_tip, {});
            auto pb1 = std::make_shared<const CBlock>(b1);
            if (!m_node.chainman->ProcessNewBlock(pb1, true, true, nullptr)) std::abort();
            CBlockIndex* b1_idx = nullptr;
            {
                LOCK(cs_main);
                b1_idx = m_node.chainman->m_blockman.LookupBlockIndex(b1.GetHash());
                fork_empty_b1_idx = b1_idx;
            }
            CBlock b2 = BuildBlockOn(b1_idx, {});
            auto pb2 = std::make_shared<const CBlock>(b2);
            if (!m_node.chainman->ProcessNewBlock(pb2, true, true, nullptr)) std::abort();
            fork_empty_hash = b2.GetHash();
        } else {
            {
                LOCK(cs_main);
                m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(fork_empty_b1_idx);
                m_node.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        last_res = "reorgEmpty";
    }

    void ReorgOrConnectConfFork()
    {
        if (!fork_conf_b1_idx) {
            CBlock b1 = BuildBlockOn(base_tip, {tx_p_alt});
            auto pb1 = std::make_shared<const CBlock>(b1);
            if (!m_node.chainman->ProcessNewBlock(pb1, true, true, nullptr)) std::abort();
            CBlockIndex* b1_idx = nullptr;
            {
                LOCK(cs_main);
                b1_idx = m_node.chainman->m_blockman.LookupBlockIndex(b1.GetHash());
                fork_conf_b1_idx = b1_idx;
            }
            CBlock b2 = BuildBlockOn(b1_idx, {});
            auto pb2 = std::make_shared<const CBlock>(b2);
            if (!m_node.chainman->ProcessNewBlock(pb2, true, true, nullptr)) std::abort();
            fork_conf_hash = b2.GetHash();
        } else {
            {
                LOCK(cs_main);
                m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(fork_conf_b1_idx);
                m_node.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        last_res = "reorgConf";
    }

    void ReconsiderOrphan()
    {
        CTransactionRef orphan;
        {
            std::lock_guard<std::mutex> lock(listener.mtx);
            orphan = txdl->GetTxToReconsider(PEER);
        }
        if (!orphan) {
            last_res = "unexpected:no_orphan";
            return;
        }
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), orphan, GetTime(), false, false);
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            PeerTxResult(orphan, res, false);
            last_res = res.m_replaced_transactions.empty() ? "recons_ok" : "recons_evict";
        } else if (res.m_state.GetResult() == TxValidationResult::TX_MISSING_INPUTS) {
            last_res = "recons_miss";
        } else {
            PeerTxResult(orphan, res, false);
            if (res.m_state.GetResult() == TxValidationResult::TX_RECONSIDERABLE) {
                last_res = "recons_rbf";
            } else if (res.m_state.GetResult() == TxValidationResult::TX_MEMPOOL_POLICY &&
                       res.m_state.GetRejectReason() == "TRUC-violation") {
                last_res = "recons_truc";
            } else {
                last_res = "unexpected:" + res.m_state.GetRejectReason();
            }
        }
    }

    Observed Observe()
    {
        Observed o;
        o.tip = "unknown";
        {
            LOCK(cs_main);
            uint256 h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
            if (h == base_hash) o.tip = "base";
            else if (h == blkA_hash) o.tip = "blkA";
            else if (h == fork_empty_hash) o.tip = "forkEmpty";
            else if (h == fork_conf_hash) o.tip = "forkConf";
        }
        o.pInMp = m_node.mempool->exists(tx_p->GetHash());
        o.c1InMp = m_node.mempool->exists(tx_c1->GetHash());
        o.c2InMp = m_node.mempool->exists(tx_c2->GetHash());
        o.c3InMp = m_node.mempool->exists(tx_c3->GetHash());
        o.cSibInMp = m_node.mempool->exists(tx_csib->GetHash());
        o.cLtInMp = m_node.mempool->exists(tx_clt->GetHash());
        o.tCbInMp = m_node.mempool->exists(tx_cb->GetHash());
        o.tLtInMp = m_node.mempool->exists(tx_lt->GetHash());
        size_t anc = 0;
        size_t p_cluster = 0;
        if (o.pInMp) {
            m_node.mempool->GetTransactionAncestry(tx_p->GetHash(), anc, p_cluster);
        }
        o.pClusterSz = static_cast<int64_t>(p_cluster);
        o.c1Orph = OrphanFromPeer(tx_c1);
        o.oConfOrph = OrphanFromPeer(tx_o_conf);
        {
            std::lock_guard<std::mutex> lock(listener.mtx);
            o.c1Recons = txdl->HaveMoreWork(PEER);
        }
        o.lastRes = last_res;
        return o;
    }
};

struct VarIdx {
    int tip, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp;
    int c1Orph, c1Recons, oConfOrph, lastRes;
};

Harness* g_core = nullptr;
VarIdx g_v;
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

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(dump_stats);
    g_core = new Harness();
    tlac_common::init_model();
    g_v.tip = tlac_common::var_index("tip");
    g_v.pInMp = tlac_common::var_index("pInMp");
    g_v.c1InMp = tlac_common::var_index("c1InMp");
    g_v.c2InMp = tlac_common::var_index("c2InMp");
    g_v.c3InMp = tlac_common::var_index("c3InMp");
    g_v.cSibInMp = tlac_common::var_index("cSibInMp");
    g_v.cLtInMp = tlac_common::var_index("cLtInMp");
    g_v.tCbInMp = tlac_common::var_index("tCbInMp");
    g_v.tLtInMp = tlac_common::var_index("tLtInMp");
    g_v.c1Orph = tlac_common::var_index("c1Orph");
    g_v.c1Recons = tlac_common::var_index("c1Recons");
    g_v.oConfOrph = tlac_common::var_index("oConfOrph");
    g_v.lastRes = tlac_common::var_index("lastRes");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    bool m_p = tlac_common::as_bool(vs[g_v.pInMp]);
    bool m_c1 = tlac_common::as_bool(vs[g_v.c1InMp]);
    bool m_c2 = tlac_common::as_bool(vs[g_v.c2InMp]);
    bool m_c3 = tlac_common::as_bool(vs[g_v.c3InMp]);
    bool m_csib = tlac_common::as_bool(vs[g_v.cSibInMp]);
    bool m_clt = tlac_common::as_bool(vs[g_v.cLtInMp]);
    bool m_tcb = tlac_common::as_bool(vs[g_v.tCbInMp]);
    bool m_tlt = tlac_common::as_bool(vs[g_v.tLtInMp]);
    bool m_c1o = tlac_common::as_bool(vs[g_v.c1Orph]);
    bool m_c1r = tlac_common::as_bool(vs[g_v.c1Recons]);
    bool m_oco = tlac_common::as_bool(vs[g_v.oConfOrph]);
    int64_t m_pcs = m_p ? (1 + (int64_t)m_c1 + (int64_t)m_c2 + (int64_t)m_c3 + (int64_t)m_csib + (int64_t)m_clt) : 0;
    std::string m_res = tlac_common::as_str(vs[g_v.lastRes]);

    if (m_tip != c.tip || m_p != c.pInMp || m_c1 != c.c1InMp || m_c2 != c.c2InMp ||
        m_c3 != c.c3InMp || m_csib != c.cSibInMp || m_clt != c.cLtInMp || m_tcb != c.tCbInMp || m_tlt != c.tLtInMp ||
        m_c1o != c.c1Orph || m_c1r != c.c1Recons || m_oco != c.oConfOrph ||
        m_pcs != c.pClusterSz || m_res != c.lastRes) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "reorgmempool mismatch step %zu (%s): "
                                     "model=(tip=%s p=%d c1=%d c2=%d c3=%d csib=%d clt=%d tcb=%d tlt=%d c1o=%d c1r=%d oco=%d pcs=%lld res=%s) "
                                     "core=(tip=%s p=%d c1=%d c2=%d c3=%d csib=%d clt=%d tcb=%d tlt=%d c1o=%d c1r=%d oco=%d pcs=%lld res=%s)",
                                     step, act,
                                     m_tip.c_str(), (int)m_p, (int)m_c1, (int)m_c2, (int)m_c3, (int)m_csib, (int)m_clt,
                                     (int)m_tcb, (int)m_tlt, (int)m_c1o, (int)m_c1r, (int)m_oco,
                                     (long long)m_pcs, m_res.c_str(),
                                     c.tip.c_str(), (int)c.pInMp, (int)c.c1InMp, (int)c.c2InMp, (int)c.c3InMp, (int)c.cSibInMp, (int)c.cLtInMp,
                                     (int)c.tCbInMp, (int)c.tLtInMp, (int)c.c1Orph, (int)c.c1Recons, (int)c.oConfOrph,
                                     (long long)c.pClusterSz, c.lastRes.c_str());
    }
    return true;
}

bool apply_action(const char* act)
{
    if (std::strcmp(act, "SubmitC1") == 0) {
        g_core->SubmitPeerTx(g_core->tx_c1);
        return true;
    }
    if (std::strcmp(act, "SubmitPOr1p1c") == 0) {
        g_core->SubmitPeerTx(g_core->tx_p);
        return true;
    }
    if (std::strcmp(act, "SubmitC2") == 0) {
        g_core->SubmitChildDirect(g_core->tx_c2);
        return true;
    }
    if (std::strcmp(act, "SubmitC3") == 0) {
        g_core->SubmitChildDirect(g_core->tx_c3);
        return true;
    }
    if (std::strcmp(act, "SubmitCSib") == 0) {
        g_core->SubmitChildDirect(g_core->tx_csib);
        return true;
    }
    if (std::strcmp(act, "SubmitCLt") == 0) {
        g_core->SubmitChildDirect(g_core->tx_clt);
        return true;
    }
    if (std::strcmp(act, "SubmitOConf") == 0) {
        g_core->SubmitPeerTx(g_core->tx_o_conf);
        return true;
    }
    if (std::strcmp(act, "SubmitTCb") == 0) {
        g_core->SubmitChildDirect(g_core->tx_cb);
        return true;
    }
    if (std::strcmp(act, "SubmitTLt") == 0) {
        g_core->SubmitChildDirect(g_core->tx_lt);
        return true;
    }
    if (std::strcmp(act, "MineBlockA") == 0) {
        g_core->MineBlockA();
        return true;
    }
    if (std::strcmp(act, "DisconnectBlockA") == 0) {
        g_core->DisconnectBlockA();
        return true;
    }
    if (std::strcmp(act, "ReorgToEmptyFork") == 0) {
        g_core->ReorgToEmptyFork();
        return true;
    }
    if (std::strcmp(act, "ReorgOrConnectConfFork") == 0) {
        g_core->ReorgOrConnectConfFork();
        return true;
    }
    if (std::strcmp(act, "ReconsiderOrphan") == 0) {
        g_core->ReconsiderOrphan();
        return true;
    }
    return false;
}

int bfs_reset_cb(void* raw, size_t)
{
    g_core->Reset();
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    if (!apply_action(act)) {
        tlac_common::mismatch(false, "unknown action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), step_idx, act, false));
}

int run_bfs_mode()
{
    g_ran_bfs = true;
    tlac_common::BfsStats ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    size_t reached = 0;
    int rc = tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [](size_t) {
            g_core->Reset();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!apply_action(act)) {
                tlac_common::mismatch(true, "unknown action: %s", act);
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

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
