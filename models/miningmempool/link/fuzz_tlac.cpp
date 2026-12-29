#include "../../../tools/fuzz_tlac_common.h"

#include <addresstype.h>
#include <chain.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/tx_verify.h>
#include <consensus/validation.h>
#include <interfaces/mining.h>
#include <kernel/types.h>
#include <node/kernel_notifications.h>
#include <node/miner.h>
#include <node/mining_types.h>
#include <policy/feerate.h>
#include <policy/policy.h>
#include <policy/truc_policy.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <script/script.h>
#include <script/solver.h>
#include <sync.h>
#include <test/util/setup_common.h>
#include <test/util/txmempool.h>
#include <txmempool.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <exception>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"miningmempool_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;
constexpr size_t BAILOUT_POOL_EXACT = 1000;
constexpr size_t BAILOUT_POOL_SIZE = 1002;

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             const std::vector<CAmount>& out_vals, int32_t version, const CKey& key,
                             uint32_t lock_time = 0)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = lock_time;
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

struct TipListener final : public CValidationInterface {
    std::mutex mtx;
    uint256 last_connected;
    uint256 last_updated;

    void BlockConnected(const kernel::ChainstateRole& role, const std::shared_ptr<const CBlock>&, const CBlockIndex* pindex) override
    {
        if (role.historical || !pindex) return;
        std::lock_guard<std::mutex> lock(mtx);
        last_connected = pindex->GetBlockHash();
    }

    void UpdatedBlockTip(const CBlockIndex* pindexNew, const CBlockIndex*, bool) override
    {
        if (!pindexNew) return;
        std::lock_guard<std::mutex> lock(mtx);
        last_updated = pindexNew->GetBlockHash();
    }
};

struct Observed {
    std::string tip;
    std::string val_tip;
    bool p_mp{false};
    bool c1_mp{false};
    bool c2_mp{false};
    bool s_mp{false};
    bool nf_mp{false};
    int d_c1{0};
    int d_c2{0};
    int d_p{0};
    bool p_prio_in_mp{false};
    bool c1_prio_in_mp{false};
    bool c2_prio_in_mp{false};
    std::optional<CAmount> p_prio_mod_fee;
    std::optional<CAmount> c1_prio_mod_fee;
    std::optional<CAmount> c2_prio_mod_fee;
    bool alt_mp{false};
    size_t bailout_pool{0};
    bool clock_min_diff{false};
    bool min_diff{true};
    size_t mp_size{0};
    std::string mined_on;
    int mined_mask{0};
    std::string tmpl_prev;
    int tmpl_mask{0};
    bool tmpl_intr{false};
    bool tmpl_subd{false};
    int64_t tx_upd{0};
    std::string last_res;
    std::array<int64_t, 6> weight{};
    std::array<int64_t, 6> adj_weight{};
};

struct IHarness {
    virtual ~IHarness() = default;
    virtual void Reset() = 0;
    virtual Observed Observe() = 0;
    virtual bool ApplyAction(const char* act) = 0;
};

struct Harness final : TestChain100Setup, IHarness {
    TipListener listener;
    CScript spk;
    std::unique_ptr<interfaces::Mining> mining;
    node::BlockCreateOptions block_opts;
    std::unique_ptr<interfaces::BlockTemplate> tmpl;

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint256 mined_hash;
    uint256 comp_hash;
    uint256 comp_conf_hash;
    uint256 fork2_hash;
    std::vector<CBlockIndex*> mined_idxs;
    std::string mined_on{"none"};
    CBlockIndex* comp_idx{nullptr};
    CBlockIndex* comp_conf_idx{nullptr};
    CBlockIndex* fork1_idx{nullptr};
    uint32_t block_tag{1};

    CTransactionRef fund_tx;
    CTransactionRef fund_s_tx;
    CTransactionRef fanout_tx;
    CTransactionRef tx_p;
    CTransactionRef tx_c1;
    CTransactionRef tx_c2;
    CTransactionRef tx_p_alt;
    CTransactionRef tx_s;
    CTransactionRef tx_nf;
    CScript p2sh_true_spk;
    std::vector<CTransactionRef> bailout_txs;
    size_t bailout_pool{0};
    bool clock_min_diff{false};

    CTransactionRef tmpl_orig_cb;
    CTransactionRef submitted_cb;
    uint32_t submitted_version{0};
    uint32_t submitted_time{0};
    uint32_t submitted_nonce{0};
    uint256 submitted_block_hash;

    int mined_mask{0};
    bool tmpl_intr{false};
    bool tmpl_subd{false};
    unsigned int base_tx_upd{0};
    std::string last_res{"none"};

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{
            .extra_args = {"-minrelaytxfee=0.00000100", "-incrementalrelayfee=0.00000100", "-nodebuglogfile"},
            .setup_net = false,
            .setup_validation_interface = true}}
    {
        spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        p2sh_true_spk = GetScriptForDestination(ScriptHash(CScript() << OP_1));
        CreateAndProcessBlock({}, spk, true);
        CreateAndProcessBlock({}, spk, true);
        CTransactionRef cb0 = m_coinbase_txns[0];
        fund_tx = MakeSignedTx(cb0, 0, spk, {20 * COIN}, 2, coinbaseKey);
        fund_s_tx = MakeSignedTx(m_coinbase_txns[1], 0, spk, {20 * COIN, 20 * COIN}, 2, coinbaseKey);
        fanout_tx = MakeSignedTx(m_coinbase_txns[2], 0, p2sh_true_spk, std::vector<CAmount>(BAILOUT_POOL_SIZE, 300000), 2, coinbaseKey);
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}, CMutableTransaction{*fund_s_tx}, CMutableTransaction{*fanout_tx}}, spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }

        tx_p = MakeSignedTx(fund_tx, 0, spk, {10 * COIN, 10 * COIN - 200}, TRUC_VERSION, coinbaseKey);
        tx_c1 = MakeSignedTx(tx_p, 0, spk, {10 * COIN - 200}, TRUC_VERSION, coinbaseKey);
        tx_c2 = MakeSignedTx(tx_p, 1, spk, {10 * COIN - 200 - 50000}, TRUC_VERSION, coinbaseKey);
        tx_p_alt = MakeSignedTx(fund_tx, 0, spk, {20 * COIN - 200}, 2, coinbaseKey);
        CScript multisig_spk = CScript() << OP_1 << ToByteVector(coinbaseKey.GetPubKey()) << OP_1 << OP_CHECKMULTISIG;
        tx_s = MakeSignedTx(fund_s_tx, 0, multisig_spk, {20 * COIN - 10000}, 2, coinbaseKey);
        tx_nf = MakeSignedTx(fund_s_tx, 1, spk, {20 * COIN - 10000}, 2, coinbaseKey, static_cast<uint32_t>(base_tip->nHeight + 10));

        block_opts.use_mempool = true;
        block_opts.block_min_fee_rate = CFeeRate{5000};
        block_opts.coinbase_output_script = spk;
        block_opts.test_block_validity = true;

        m_node.validation_signals->RegisterValidationInterface(&listener);
        mining = interfaces::MakeMining(m_node, false);
        Reset();
    }

    ~Harness()
    {
        tmpl.reset();
        mining.reset();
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

    int MaskOfVtx(const std::vector<CTransactionRef>& vtx) const
    {
        int m = 0;
        for (size_t i = 1; i < vtx.size(); ++i) {
            const Txid& h = vtx[i]->GetHash();
            if (h == tx_p->GetHash()) m |= 1;
            else if (h == tx_c1->GetHash()) m |= 2;
            else if (h == tx_c2->GetHash()) m |= 4;
            else if (h == tx_s->GetHash()) m |= 16;
            else if (h == tx_nf->GetHash()) m |= 32;
            else m |= 8;
        }
        return m;
    }

    std::string NameOfHash(const uint256& h) const
    {
        if (h == base_hash) return "base";
        if (!mined_hash.IsNull() && h == mined_hash) return "mined";
        if (!comp_hash.IsNull() && h == comp_hash) return "comp";
        if (!comp_conf_hash.IsNull() && h == comp_conf_hash) return "compConf";
        if (!fork2_hash.IsNull() && h == fork2_hash) return "fork2";
        return "other";
    }

    void EnsureBailoutTxs()
    {
        if (!bailout_txs.empty()) return;
        bailout_txs.reserve(BAILOUT_POOL_SIZE);
        const CScript redeem = CScript() << OP_1;
        const std::vector<unsigned char> redeem_bytes(redeem.begin(), redeem.end());
        for (uint32_t i = 0; i < BAILOUT_POOL_SIZE; ++i) {
            CMutableTransaction tx;
            tx.version = 2;
            tx.nLockTime = 0;
            tx.vin.resize(1);
            tx.vin[0].prevout = COutPoint(fanout_tx->GetHash(), i);
            tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            tx.vin[0].scriptSig = CScript() << redeem_bytes;
            for (int k = 0; k < 32; ++k) {
                tx.vout.emplace_back(2000, p2sh_true_spk);
            }
            bailout_txs.push_back(MakeTransactionRef(tx));
        }
    }

    void ClearMempoolAndDeltas()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& tx : {tx_c2, tx_c1, tx_p, tx_p_alt, tx_s, tx_nf}) {
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
            m_node.mempool->ClearPrioritisation(tx->GetHash());
        }
        if (bailout_pool > 0) {
            for (size_t i = 0; i < bailout_pool; ++i) {
                const auto& tx = bailout_txs[i];
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
                }
            }
            bailout_pool = 0;
        }
    }

    void ClearTemplateSubmission()
    {
        tmpl_orig_cb = tmpl ? tmpl->getBlock().vtx[0] : nullptr;
        submitted_cb.reset();
        submitted_version = 0;
        submitted_time = 0;
        submitted_nonce = 0;
        submitted_block_hash.SetNull();
        tmpl_intr = false;
        tmpl_subd = false;
    }

    void Reset() override
    {
        SetMockTime(std::chrono::seconds{base_tip->GetBlockTime()});
        clock_min_diff = false;
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        BlockValidationState state;
        for (CBlockIndex* idx : mined_idxs) {
            m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
        }
        for (CBlockIndex* idx : {comp_idx, comp_conf_idx, fork1_idx}) {
            if (idx != nullptr) {
                m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
            }
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        mined_idxs.clear();
        mined_on = "none";
        comp_idx = nullptr;
        comp_conf_idx = nullptr;
        fork1_idx = nullptr;
        mined_hash.SetNull();
        comp_hash.SetNull();
        comp_conf_hash.SetNull();
        fork2_hash.SetNull();
        mined_mask = 0;
        ClearMempoolAndDeltas();
        {
            std::lock_guard<std::mutex> lock(listener.mtx);
            listener.last_connected = base_hash;
            listener.last_updated = base_hash;
        }
        tmpl = mining->createNewBlock(block_opts, false);
        if (!tmpl) std::abort();
        ClearTemplateSubmission();
        base_tx_upd = m_node.mempool->GetTransactionsUpdated();
        last_res = "none";
    }

    std::string ClassifyTxSubmit(const MempoolAcceptResult& res) const
    {
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            return res.m_replaced_transactions.empty() ? "mp_ok" : "sib_evict";
        }
        const std::string& reason = res.m_state.GetRejectReason();
        if (res.m_state.GetResult() == TxValidationResult::TX_RECONSIDERABLE) {
            if (reason == "min relay fee not met") return "fee_fail";
            if (reason == "insufficient fee" || reason == "insufficient fee (including sibling eviction)") {
                const std::string& debug = res.m_state.GetDebugMessage();
                if (debug.find("less fees than conflicting txs") != std::string::npos) return "rbf_fail";
                if (debug.find("not enough additional fees to relay") != std::string::npos) return "rbf_relay_fail";
                return "err_" + reason + "_" + debug;
            }
            if (reason == "replacement-failed") return "diag_fail";
        }
        if (res.m_state.GetResult() == TxValidationResult::TX_MEMPOOL_POLICY && reason == "TRUC-violation") return "truc_fail";
        return "err_" + reason;
    }

    void DoSubmitTx(const CTransactionRef& tx)
    {
        LOCK(cs_main);
        auto res = m_node.chainman->ProcessTransaction(tx, false);
        last_res = ClassifyTxSubmit(res);
    }

    void DoStageNonFinal()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        TestMemPoolEntryHelper entry;
        TryAddToMempool(*m_node.mempool, entry.Fee(10000).Time(Now<NodeSeconds>()).Height(base_tip->nHeight).SigOpsCost(4).FromTx(tx_nf));
        last_res = "mp_ok";
    }

    void DoFillBailoutPool(size_t count)
    {
        EnsureBailoutTxs();
        LOCK(cs_main);
        Chainstate& cs = m_node.chainman->ActiveChainstate();
        const int64_t now = GetTime();
        for (size_t i = 0; i < count; ++i) {
            auto res = AcceptToMemoryPool(cs, bailout_txs[i], now, false, false);
            if (res.m_result_type != MempoolAcceptResult::ResultType::VALID) std::abort();
        }
        bailout_pool = count;
        last_res = "pool_ok";
    }

    void DoPrioritise(const CTransactionRef& tx, CAmount delta)
    {
        m_node.mempool->PrioritiseTransaction(tx->GetHash(), delta);
        last_res = "prio_ok";
    }

    void DoCreateNewTemplate(int mode)
    {
        node::BlockCreateOptions opts{block_opts};
        if (mode == 1) {
            opts.block_max_weight = 8845;
        } else if (mode == 2) {
            opts.block_reserved_weight = MINIMUM_BLOCK_RESERVED_WEIGHT;
            opts.block_max_weight = MINIMUM_BLOCK_RESERVED_WEIGHT;
        } else if (mode == 3) {
            opts.block_reserved_weight = MINIMUM_BLOCK_RESERVED_WEIGHT;
            opts.block_max_weight = 2700;
        } else if (mode == 4) {
            opts.block_max_weight = 8676;
        } else if (mode == 5) {
            opts.coinbase_output_max_additional_sigops = MAX_BLOCK_SIGOPS_COST - 80;
        } else if (mode == 6) {
            opts.block_reserved_weight = MINIMUM_BLOCK_RESERVED_WEIGHT;
            opts.block_max_weight = 6000;
        }
        std::unique_ptr<interfaces::BlockTemplate> t;
        try {
            t = mining->createNewBlock(opts, false);
        } catch (const std::exception&) {
            last_res = "tmpl_err";
            return;
        }
        if (!t) std::abort();
        tmpl = std::move(t);
        ClearTemplateSubmission();
        last_res = "tmpl_new";
    }

    void DoInterruptWait()
    {
        tmpl->interruptWait();
        tmpl_intr = true;
        last_res = "intr_ok";
    }

    void DoAdvanceClockMinDiff()
    {
        SetMockTime(std::chrono::seconds{base_tip->GetBlockTime() + 20 * 60 + 1});
        clock_min_diff = true;
        last_res = "clk_ok";
    }

    void DoWaitNextMode(int mode)
    {
        node::BlockWaitOptions wopts;
        if (mode == 0) {
            wopts.timeout = MillisecondsDouble{0};
            wopts.fee_threshold = 1000;
        } else if (mode == 1) {
            wopts.timeout = MillisecondsDouble{0};
            wopts.fee_threshold = 10000;
        } else if (mode == 2) {
            wopts.timeout = MillisecondsDouble{0};
            wopts.fee_threshold = MAX_MONEY;
        } else if (mode == 4) {
            wopts.timeout = MillisecondsDouble{0};
            wopts.fee_threshold = 0;
        } else {
            wopts.timeout = MillisecondsDouble{600};
            wopts.fee_threshold = MAX_MONEY;
        }
        const auto t0 = SteadyClock::now();
        auto next_t = tmpl->waitNext(wopts);
        const auto elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(SteadyClock::now() - t0);
        tmpl_intr = false;
        if (mode == 3 && elapsed.count() >= 500) {
            last_res = "wait_slow";
            return;
        }
        if (next_t) {
            tmpl = std::move(next_t);
            ClearTemplateSubmission();
            last_res = "wait_new";
        } else {
            last_res = "wait_null";
        }
    }

    void DoSubmitInvalidSolution()
    {
        CBlock blk = tmpl->getBlock();
        CMutableTransaction cb{*tmpl_orig_cb};
        cb.vin[0].scriptSig = CScript();
        CTransactionRef bad_cb = MakeTransactionRef(cb);
        uint32_t ver = static_cast<uint32_t>(blk.nVersion);
        uint32_t t = blk.nTime;
        uint32_t nonce = 0;
        const auto& consensus = m_node.chainman->GetConsensus();
        while (true) {
            CBlock copy{blk};
            node::AddMerkleRootAndCoinbase(copy, bad_cb, ver, t, nonce);
            if (CheckProofOfWork(copy.GetHash(), copy.nBits, consensus)) {
                break;
            }
            ++nonce;
        }
        std::string reason, debug;
        bool ok = tmpl->submitSolution(ver, t, nonce, bad_cb, reason, debug);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if (!ok && reason == "bad-cb-length") {
            last_res = "sub_invalid";
        } else {
            last_res = ok ? "sub_ok" : ("sub_err_" + reason);
        }
    }

    void DoSubmitSolution()
    {
        if (!submitted_cb) {
            CBlock blk = tmpl->getBlock();
            CMutableTransaction cb{*tmpl_orig_cb};
            cb.vin[0].scriptSig << static_cast<int64_t>(block_tag++) << OP_0;
            submitted_cb = MakeTransactionRef(cb);
            submitted_version = static_cast<uint32_t>(blk.nVersion);
            submitted_time = blk.nTime;
            submitted_nonce = 0;
            const auto& consensus = m_node.chainman->GetConsensus();
            while (true) {
                CBlock copy{blk};
                node::AddMerkleRootAndCoinbase(copy, submitted_cb, submitted_version, submitted_time, submitted_nonce);
                if (CheckProofOfWork(copy.GetHash(), copy.nBits, consensus)) {
                    submitted_block_hash = copy.GetHash();
                    break;
                }
                ++submitted_nonce;
            }
        }
        std::string reason, debug;
        bool ok = tmpl->submitSolution(submitted_version, submitted_time, submitted_nonce, submitted_cb, reason, debug);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            CBlockIndex* idx = m_node.chainman->m_blockman.LookupBlockIndex(submitted_block_hash);
            if (idx != nullptr && std::find(mined_idxs.begin(), mined_idxs.end(), idx) == mined_idxs.end()) mined_idxs.push_back(idx);
        }
        if (ok) {
            mined_on = NameOfHash(tmpl->getBlockHeader().hashPrevBlock);
            mined_hash = submitted_block_hash;
            mined_mask = MaskOfVtx(tmpl->getBlock().vtx);
            tmpl_subd = true;
            last_res = "sub_ok";
        } else if (reason == "duplicate") {
            last_res = "sub_dup";
        } else if (reason == "inconclusive") {
            tmpl_subd = true;
            last_res = "sub_inconc";
        } else {
            last_res = "sub_err_" + reason;
        }
    }

    void DoMineComp(bool with_conflict)
    {
        std::vector<CTransactionRef> txns;
        if (with_conflict) txns.push_back(tx_p_alt);
        CBlock blk = BuildBlockOn(base_tip, txns);
        uint256 bh = blk.GetHash();
        bool new_blk = false;
        if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk) || !new_blk) std::abort();
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            CBlockIndex* idx = m_node.chainman->m_blockman.LookupBlockIndex(bh);
            if (with_conflict) {
                comp_conf_idx = idx;
                comp_conf_hash = bh;
            } else {
                comp_idx = idx;
                comp_hash = bh;
            }
        }
        last_res = "blk_ok";
    }

    void DoReorgFork()
    {
        CBlock f1 = BuildBlockOn(base_tip, {});
        uint256 f1h = f1.GetHash();
        bool new_blk = false;
        if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(f1), true, true, &new_blk) || !new_blk) std::abort();
        CBlockIndex* f1_ptr = nullptr;
        {
            LOCK(cs_main);
            f1_ptr = m_node.chainman->m_blockman.LookupBlockIndex(f1h);
        }
        fork1_idx = f1_ptr;
        CBlock f2 = BuildBlockOn(f1_ptr, {});
        uint256 f2h = f2.GetHash();
        if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(f2), true, true, &new_blk) || !new_blk) std::abort();
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        fork2_hash = f2h;
        last_res = "reorg_ok";
    }

    int64_t ObservedAdjWeight(const CTransactionRef& tx) const
    {
        LOCK(m_node.mempool->cs);
        if (auto it = m_node.mempool->GetIter(tx->GetHash())) {
            return (*it)->GetAdjustedWeight();
        }
        return GetSigOpsAdjustedWeight(
            GetTransactionWeight(*tx),
            static_cast<int64_t>(GetLegacySigOpCount(*tx)) * WITNESS_SCALE_FACTOR,
            DEFAULT_BYTES_PER_SIGOP);
    }

    Observed Observe() override
    {
        Observed o;
        uint256 tip_h;
        {
            LOCK(cs_main);
            tip_h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
        }
        o.tip = NameOfHash(tip_h);

        uint256 lc, lu;
        {
            std::lock_guard<std::mutex> lock(listener.mtx);
            lc = listener.last_connected;
            lu = listener.last_updated;
        }
        std::optional<uint256> notif_tip;
        {
            LOCK(m_node.notifications->m_tip_block_mutex);
            notif_tip = m_node.notifications->TipBlock();
        }
        o.val_tip = (lc == lu && notif_tip && *notif_tip == lu) ? NameOfHash(lu) : "mismatch";

        {
            LOCK(m_node.mempool->cs);
            o.p_mp = m_node.mempool->exists(tx_p->GetHash());
            o.c1_mp = m_node.mempool->exists(tx_c1->GetHash());
            o.c2_mp = m_node.mempool->exists(tx_c2->GetHash());
            o.alt_mp = m_node.mempool->exists(tx_p_alt->GetHash());
            o.s_mp = m_node.mempool->exists(tx_s->GetHash());
            o.nf_mp = m_node.mempool->exists(tx_nf->GetHash());
            o.mp_size = m_node.mempool->size();
        }
        o.bailout_pool = bailout_pool;
        o.clock_min_diff = clock_min_diff;
        o.min_diff = true;

        for (const auto& info : m_node.mempool->GetPrioritisedTransactions()) {
            if (info.txid == tx_p->GetHash()) {
                if (info.delta == 20000) o.d_p = 1;
                else if (info.delta == 855) o.d_p = 2;
                else o.d_p = 99;
                o.p_prio_in_mp = info.in_mempool;
                o.p_prio_mod_fee = info.modified_fee;
            } else if (info.txid == tx_c1->GetHash()) {
                if (info.delta == 20000) o.d_c1 = 1;
                else if (info.delta == 80000) o.d_c1 = 2;
                else if (info.delta == 49800) o.d_c1 = 3;
                else if (info.delta == 49817) o.d_c1 = 4;
                else o.d_c1 = 99;
                o.c1_prio_in_mp = info.in_mempool;
                o.c1_prio_mod_fee = info.modified_fee;
            } else if (info.txid == tx_c2->GetHash()) {
                if (info.delta == -50000) o.d_c2 = -1;
                else o.d_c2 = 99;
                o.c2_prio_in_mp = info.in_mempool;
                o.c2_prio_mod_fee = info.modified_fee;
            }
        }

        o.mined_on = mined_on;
        o.mined_mask = mined_mask;
        o.tmpl_prev = NameOfHash(tmpl->getBlockHeader().hashPrevBlock);
        o.tmpl_mask = MaskOfVtx(tmpl->getBlock().vtx);
        o.tmpl_intr = tmpl_intr;
        o.tmpl_subd = tmpl_subd;
        o.tx_upd = static_cast<int64_t>(m_node.mempool->GetTransactionsUpdated() - base_tx_upd);
        o.last_res = last_res;
        o.weight = {GetTransactionWeight(*tx_p), GetTransactionWeight(*tx_c1), GetTransactionWeight(*tx_c2), GetTransactionWeight(*tx_p_alt), GetTransactionWeight(*tx_s), GetTransactionWeight(*tx_nf)};
        o.adj_weight = {ObservedAdjWeight(tx_p), ObservedAdjWeight(tx_c1), ObservedAdjWeight(tx_c2), ObservedAdjWeight(tx_p_alt), ObservedAdjWeight(tx_s), ObservedAdjWeight(tx_nf)};
        return o;
    }

    bool ApplyAction(const char* act) override
    {
        if (std::strcmp(act, "SubmitP") == 0) { DoSubmitTx(tx_p); return true; }
        if (std::strcmp(act, "SubmitC1") == 0) { DoSubmitTx(tx_c1); return true; }
        if (std::strcmp(act, "SubmitC2") == 0) { DoSubmitTx(tx_c2); return true; }
        if (std::strcmp(act, "SubmitS") == 0) { DoSubmitTx(tx_s); return true; }
        if (std::strcmp(act, "StageNonFinal") == 0) { DoStageNonFinal(); return true; }
        if (std::strcmp(act, "FillBailoutPool") == 0) { DoFillBailoutPool(BAILOUT_POOL_SIZE); return true; }
        if (std::strcmp(act, "FillBailoutPoolExact") == 0) { DoFillBailoutPool(BAILOUT_POOL_EXACT); return true; }
        if (std::strcmp(act, "PrioritiseC1Lo") == 0) { DoPrioritise(tx_c1, 20000); return true; }
        if (std::strcmp(act, "PrioritiseC1Hi") == 0) { DoPrioritise(tx_c1, 60000); return true; }
        if (std::strcmp(act, "PrioritiseP") == 0) { DoPrioritise(tx_p, 20000); return true; }
        if (std::strcmp(act, "DeprioritiseC2") == 0) { DoPrioritise(tx_c2, -50000); return true; }
        if (std::strcmp(act, "PrioritisePMin") == 0) { DoPrioritise(tx_p, 855); return true; }
        if (std::strcmp(act, "PrioritiseC1Eq") == 0) { DoPrioritise(tx_c1, 49800); return true; }
        if (std::strcmp(act, "PrioritiseC1Bw") == 0) { DoPrioritise(tx_c1, 17); return true; }
        if (std::strcmp(act, "CreateNewTemplate") == 0) { DoCreateNewTemplate(0); return true; }
        if (std::strcmp(act, "CreateNewTemplateTight") == 0) { DoCreateNewTemplate(1); return true; }
        if (std::strcmp(act, "CreateNewTemplateMinWeight") == 0) { DoCreateNewTemplate(2); return true; }
        if (std::strcmp(act, "CreateNewTemplateBailout") == 0) { DoCreateNewTemplate(3); return true; }
        if (std::strcmp(act, "CreateNewTemplateExactWeight") == 0) { DoCreateNewTemplate(4); return true; }
        if (std::strcmp(act, "CreateNewTemplateSigopCap") == 0) { DoCreateNewTemplate(5); return true; }
        if (std::strcmp(act, "CreateNewTemplateBailoutEq") == 0) { DoCreateNewTemplate(6); return true; }
        if (std::strcmp(act, "InterruptWait") == 0) { DoInterruptWait(); return true; }
        if (std::strcmp(act, "AdvanceClockMinDiff") == 0) { DoAdvanceClockMinDiff(); return true; }
        if (std::strcmp(act, "WaitNext") == 0) { DoWaitNextMode(0); return true; }
        if (std::strcmp(act, "WaitNextExactFee") == 0) { DoWaitNextMode(1); return true; }
        if (std::strcmp(act, "WaitNextMaxFee") == 0) { DoWaitNextMode(2); return true; }
        if (std::strcmp(act, "WaitNextZeroFee") == 0) { DoWaitNextMode(4); return true; }
        if (std::strcmp(act, "WaitNextTipFast") == 0) { DoWaitNextMode(3); return true; }
        if (std::strcmp(act, "SubmitInvalidSolution") == 0) { DoSubmitInvalidSolution(); return true; }
        if (std::strcmp(act, "SubmitSolution") == 0) { DoSubmitSolution(); return true; }
        if (std::strcmp(act, "MineCompEmpty") == 0) { DoMineComp(false); return true; }
        if (std::strcmp(act, "MineCompConf") == 0) { DoMineComp(true); return true; }
        if (std::strcmp(act, "ReorgToFork") == 0) { DoReorgFork(); return true; }
        return false;
    }
};

struct MainChainHarness final : TestingSetup, IHarness {
    std::unique_ptr<interfaces::Mining> mining;
    node::BlockCreateOptions block_opts;
    std::unique_ptr<interfaces::BlockTemplate> tmpl;
    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    bool clock_min_diff{false};
    std::string last_res{"none"};

    MainChainHarness() : TestingSetup{
        ChainType::MAIN,
        TestOpts{
            .extra_args = {"-nodebuglogfile"},
            .setup_net = false,
            .setup_validation_interface = true}}
    {
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }
        block_opts.use_mempool = false;
        block_opts.test_block_validity = false;
        mining = interfaces::MakeMining(m_node, false);
        Reset();
    }

    ~MainChainHarness() override
    {
        tmpl.reset();
        mining.reset();
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    void Reset() override
    {
        SetMockTime(std::chrono::seconds{base_tip->GetBlockTime()});
        clock_min_diff = false;
        tmpl = mining->createNewBlock(block_opts, false);
        if (!tmpl) std::abort();
        last_res = "none";
    }

    Observed Observe() override
    {
        Observed o;
        uint256 tip_h;
        {
            LOCK(cs_main);
            tip_h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
        }
        o.tip = (tip_h == base_hash) ? "base" : "other";
        std::optional<uint256> notif_tip;
        {
            LOCK(m_node.notifications->m_tip_block_mutex);
            notif_tip = m_node.notifications->TipBlock();
        }
        o.val_tip = (notif_tip && *notif_tip == base_hash) ? "base" : "mismatch";
        o.mined_on = "none";
        o.tmpl_prev = (tmpl->getBlockHeader().hashPrevBlock == base_hash) ? "base" : "other";
        o.clock_min_diff = clock_min_diff;
        o.min_diff = false;
        o.last_res = last_res;
        o.weight = {844, 668, 668, 668, 676, 668};
        o.adj_weight = {844, 668, 668, 668, 1600, 668};
        return o;
    }

    bool ApplyAction(const char* act) override
    {
        if (std::strcmp(act, "AdvanceClockMinDiff") == 0) {
            SetMockTime(std::chrono::seconds{base_tip->GetBlockTime() + 20 * 60 + 1});
            clock_min_diff = true;
            last_res = "clk_ok";
            return true;
        }
        if (std::strcmp(act, "WaitNextMaxFee") == 0) {
            node::BlockWaitOptions wopts;
            wopts.timeout = MillisecondsDouble{0};
            wopts.fee_threshold = MAX_MONEY;
            auto next_t = tmpl->waitNext(wopts);
            if (next_t) {
                tmpl = std::move(next_t);
                last_res = "wait_new";
            } else {
                last_res = "wait_null";
            }
            return true;
        }
        return false;
    }
};

struct VarIdx {
    int tip, valTip, pInMp, c1InMp, c2InMp, sInMp, nfInMp, deltaC1, deltaC2;
    int minedTxs, tmplPrev, tmplTxs, tmplIntr, tmplSubd, txUpd, lastRes;
    int deltaP, alt, minedOn, txWeight, txAdjWeight, bailoutPool, clockMinDiff, minDiff;
};

IHarness* g_core = nullptr;
bool g_use_main_chain = false;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
VarIdx g_v;
int g_nvars = 0;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

IHarness* make_harness()
{
    if (g_use_main_chain) return new MainChainHarness();
    return new Harness();
}

void reset_harness()
{
    if (++g_reset_count >= HARNESS_REFRESH_PERIOD) {
        delete g_core;
        g_core = make_harness();
        g_reset_count = 0;
        return;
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
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    tlac_common::global_tmp().ensure("miningmp_tlac");
    std::atexit(on_exit_cleanup);

    tlac_common::init_model();
    g_nvars = tlac_fuzz_nvars();
    g_v.tip = tlac_common::var_index("tip");
    g_v.valTip = tlac_common::var_index("valTip");
    g_v.pInMp = tlac_common::var_index("pInMp");
    g_v.c1InMp = tlac_common::var_index("c1InMp");
    g_v.c2InMp = tlac_common::var_index("c2InMp");
    g_v.sInMp = tlac_common::var_index("sInMp");
    g_v.nfInMp = tlac_common::var_index("nfInMp");
    g_v.deltaC1 = tlac_common::var_index("deltaC1");
    g_v.deltaC2 = tlac_common::var_index("deltaC2");
    g_v.minedTxs = tlac_common::var_index("minedTxs");
    g_v.tmplPrev = tlac_common::var_index("tmplPrev");
    g_v.tmplTxs = tlac_common::var_index("tmplTxs");
    g_v.tmplIntr = tlac_common::var_index("tmplIntr");
    g_v.tmplSubd = tlac_common::var_index("tmplSubd");
    g_v.txUpd = tlac_common::var_index("txUpd");
    g_v.lastRes = tlac_common::var_index("lastRes");
    g_v.deltaP = tlac_common::var_index("deltaP");
    g_v.alt = tlac_common::var_index("alt");
    g_v.minedOn = tlac_common::var_index("minedOn");
    g_v.txWeight = tlac_common::var_index("txWeight");
    g_v.txAdjWeight = tlac_common::var_index("txAdjWeight");
    g_v.bailoutPool = tlac_common::var_index("bailoutPool");
    g_v.clockMinDiff = tlac_common::var_index("clockMinDiff");
    g_v.minDiff = tlac_common::var_index("minDiff");

    if (tlac_fuzz_reset(0) != TLAC_OK) std::abort();
    g_use_main_chain = !tlac_common::as_bool(tlac_common::cur_var(g_v.minDiff));
    g_core = make_harness();
}

int set_to_txmask(tlac_v s)
{
    int m = 0;
    size_t n = tlac_v_len(s);
    for (size_t i = 0; i < n; ++i) {
        const char* name = tlac_common::as_cstr(tlac_v_set_elem(s, i));
        if (std::strcmp(name, "P") == 0) m |= 1;
        else if (std::strcmp(name, "C1") == 0) m |= 2;
        else if (std::strcmp(name, "C2") == 0) m |= 4;
        else if (std::strcmp(name, "S") == 0) m |= 16;
        else if (std::strcmp(name, "NF") == 0) m |= 32;
        else m |= 8;
    }
    return m;
}

bool prio_info_matches(int d, bool in_mp, CAmount base_fee, CAmount delta_amt, bool obs_in_mp, const std::optional<CAmount>& obs_mod)
{
    if (d == 0) return true;
    if (obs_in_mp != in_mp) return false;
    if (in_mp) return obs_mod.has_value() && *obs_mod == base_fee + delta_amt;
    return !obs_mod.has_value();
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 64> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    std::string m_val = tlac_common::as_str(vs[g_v.valTip]);
    bool m_p = tlac_common::as_bool(vs[g_v.pInMp]);
    bool m_c1 = tlac_common::as_bool(vs[g_v.c1InMp]);
    bool m_c2 = tlac_common::as_bool(vs[g_v.c2InMp]);
    bool m_s = tlac_common::as_bool(vs[g_v.sInMp]);
    bool m_nf = tlac_common::as_bool(vs[g_v.nfInMp]);
    int m_d1 = tlac_common::as_i32(vs[g_v.deltaC1]);
    int m_d2 = tlac_common::as_i32(vs[g_v.deltaC2]);
    int m_mm = set_to_txmask(vs[g_v.minedTxs]);
    std::string m_tp = tlac_common::as_str(vs[g_v.tmplPrev]);
    int m_tm = set_to_txmask(vs[g_v.tmplTxs]);
    bool m_ti = tlac_common::as_bool(vs[g_v.tmplIntr]);
    bool m_ts = tlac_common::as_bool(vs[g_v.tmplSubd]);
    int64_t m_tu = tlac_common::as_int(vs[g_v.txUpd]);
    std::string m_res = tlac_common::as_str(vs[g_v.lastRes]);
    int m_dp = tlac_common::as_i32(vs[g_v.deltaP]);
    bool m_alt = std::strcmp(tlac_common::as_cstr(vs[g_v.alt]), "mp") == 0;
    std::string m_on = tlac_common::as_str(vs[g_v.minedOn]);
    size_t m_bp = static_cast<size_t>(tlac_common::as_int(vs[g_v.bailoutPool]));
    bool m_clk = tlac_common::as_bool(vs[g_v.clockMinDiff]);
    bool m_md = tlac_common::as_bool(vs[g_v.minDiff]);
    int64_t m_tu_total = m_tu + static_cast<int64_t>(m_bp);
    size_t m_mp_size = static_cast<size_t>(m_p) + static_cast<size_t>(m_c1) + static_cast<size_t>(m_c2) +
                       static_cast<size_t>(m_alt) + static_cast<size_t>(m_s) + static_cast<size_t>(m_nf) + m_bp;
    std::array<int64_t, 6> m_w{
        tlac_common::fcn_str_int(vs[g_v.txWeight], "P"), tlac_common::fcn_str_int(vs[g_v.txWeight], "C1"),
        tlac_common::fcn_str_int(vs[g_v.txWeight], "C2"), tlac_common::fcn_str_int(vs[g_v.txWeight], "ALT"),
        tlac_common::fcn_str_int(vs[g_v.txWeight], "S"), tlac_common::fcn_str_int(vs[g_v.txWeight], "NF")};
    std::array<int64_t, 6> m_aw{
        tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "P"), tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "C1"),
        tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "C2"), tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "ALT"),
        tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "S"), tlac_common::fcn_str_int(vs[g_v.txAdjWeight], "NF")};

    const CAmount dp_amt = (m_dp == 0) ? 0 : (m_dp == 1 ? 20000 : 855);
    const CAmount d1_amt = (m_d1 == 0) ? 0 : (m_d1 == 1 ? 20000 : (m_d1 == 2 ? 80000 : (m_d1 == 3 ? 49800 : 49817)));
    const CAmount d2_amt = (m_d2 == 0) ? 0 : -50000;
    const bool prio_ok =
        prio_info_matches(m_dp, m_p, 200, dp_amt, c.p_prio_in_mp, c.p_prio_mod_fee) &&
        prio_info_matches(m_d1, m_c1, 200, d1_amt, c.c1_prio_in_mp, c.c1_prio_mod_fee) &&
        prio_info_matches(m_d2, m_c2, 50000, d2_amt, c.c2_prio_in_mp, c.c2_prio_mod_fee);

    if (m_tip != c.tip || m_val != c.val_tip || m_p != c.p_mp || m_c1 != c.c1_mp ||
        m_c2 != c.c2_mp || m_s != c.s_mp || m_nf != c.nf_mp || m_d1 != c.d_c1 || m_d2 != c.d_c2 || m_mm != c.mined_mask ||
        m_tp != c.tmpl_prev || m_tm != c.tmpl_mask || m_ti != c.tmpl_intr ||
        m_ts != c.tmpl_subd || m_tu_total != c.tx_upd || m_res != c.last_res ||
        m_dp != c.d_p || m_alt != c.alt_mp || m_on != c.mined_on || m_bp != c.bailout_pool ||
        m_clk != c.clock_min_diff || m_md != c.min_diff || !prio_ok ||
        m_mp_size != c.mp_size || m_w != c.weight || m_aw != c.adj_weight) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "miningmempool step %zu (%s): mismatch "
            "model=(tip=%s val=%s mp=%d%d%d%d%d bp=%zu clk=%d md=%d sz=%zu d=%d,%d,%d alt=%d mm=%d on=%s tp=%s tm=%d intr=%d subd=%d upd=%lld res=%s w=%lld,%lld,%lld,%lld,%lld,%lld aw=%lld,%lld,%lld,%lld,%lld,%lld) "
            "core=(tip=%s val=%s mp=%d%d%d%d%d bp=%zu clk=%d md=%d prio=%d sz=%zu d=%d,%d,%d alt=%d mm=%d on=%s tp=%s tm=%d intr=%d subd=%d upd=%lld res=%s w=%lld,%lld,%lld,%lld,%lld,%lld aw=%lld,%lld,%lld,%lld,%lld,%lld)",
            step, act,
            m_tip.c_str(), m_val.c_str(), (int)m_p, (int)m_c1, (int)m_c2, (int)m_s, (int)m_nf, m_bp, (int)m_clk, (int)m_md, m_mp_size,
            m_dp, m_d1, m_d2, (int)m_alt, m_mm, m_on.c_str(), m_tp.c_str(), m_tm, (int)m_ti, (int)m_ts, (long long)m_tu_total, m_res.c_str(),
            (long long)m_w[0], (long long)m_w[1], (long long)m_w[2], (long long)m_w[3], (long long)m_w[4], (long long)m_w[5],
            (long long)m_aw[0], (long long)m_aw[1], (long long)m_aw[2], (long long)m_aw[3], (long long)m_aw[4], (long long)m_aw[5],
            c.tip.c_str(), c.val_tip.c_str(), (int)c.p_mp, (int)c.c1_mp, (int)c.c2_mp, (int)c.s_mp, (int)c.nf_mp, c.bailout_pool, (int)c.clock_min_diff, (int)c.min_diff, (int)prio_ok, c.mp_size,
            c.d_p, c.d_c1, c.d_c2, (int)c.alt_mp, c.mined_mask, c.mined_on.c_str(), c.tmpl_prev.c_str(), c.tmpl_mask,
            (int)c.tmpl_intr, (int)c.tmpl_subd, (long long)c.tx_upd, c.last_res.c_str(),
            (long long)c.weight[0], (long long)c.weight[1], (long long)c.weight[2], (long long)c.weight[3], (long long)c.weight[4], (long long)c.weight[5],
            (long long)c.adj_weight[0], (long long)c.adj_weight[1], (long long)c.adj_weight[2], (long long)c.adj_weight[3], (long long)c.adj_weight[4], (long long)c.adj_weight[5]);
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
        []() {
            if (tlac_common::is_bfs_shard()) {
                delete g_core;
                g_core = nullptr;
            }
        });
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
