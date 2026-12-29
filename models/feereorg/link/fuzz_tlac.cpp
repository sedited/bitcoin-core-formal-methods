#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <span>

#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/mempool_entry.h>
#include <kernel/types.h>
#include <policy/feerate.h>
#include <policy/packages.h>
#include <policy/policy.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <random.h>
#include <script/script.h>
#include <script/solver.h>
#include <serialize.h>
#include <streams.h>
#include <sync.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/expected.h>
#include <util/feefrac.h>
#include <util/fees.h>
#include <util/fs.h>
#include <util/serfloat.h>
#include <util/time.h>
#include <validationinterface.h>

#define private public
#define protected public
#include <txmempool.h>
#include <policy/fees/block_policy_estimator.h>
#include <policy/fees/mempool_estimator.h>
#include <policy/fees/estimator_man.h>
#undef protected
#undef private

#include <policy/truc_policy.h>

#include <test/util/setup_common.h>
#include <validation.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"feereorg_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;

void SetTimeSec(int64_t t)
{
    SetMockTime(std::chrono::seconds{t});
}

struct MallocGuard {
    char* ptr{nullptr};
    ~MallocGuard()
    {
        if (ptr) std::free(ptr);
    }
};

struct EncDoubleFmt {
    template <typename Stream>
    void Ser(Stream& s, double v)
    {
        s << EncodeDouble(v);
    }
    template <typename Stream>
    void Unser(Stream& s, double& v)
    {
        uint64_t enc;
        s >> enc;
        v = DecodeDouble(enc);
    }
};

struct StatsSnap {
    double decay{0.0};
    unsigned int scale{0};
    std::vector<double> feerate_avg;
    std::vector<double> tx_ct_avg;
    std::vector<std::vector<double>> conf_avg;
    std::vector<std::vector<double>> fail_avg;
};

struct BpeSnap {
    int version{0};
    unsigned int best_seen{0};
    unsigned int hist_first{0};
    unsigned int hist_best{0};
    std::vector<double> buckets;
    StatsSnap med;
    StatsSnap shrt;
    StatsSnap lng;
};

void ReadStatsSnap(SpanReader& sr, StatsSnap& s)
{
    sr >> Using<EncDoubleFmt>(s.decay);
    sr >> s.scale;
    sr >> Using<VectorFormatter<EncDoubleFmt>>(s.feerate_avg);
    sr >> Using<VectorFormatter<EncDoubleFmt>>(s.tx_ct_avg);
    sr >> Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.conf_avg);
    sr >> Using<VectorFormatter<VectorFormatter<EncDoubleFmt>>>(s.fail_avg);
}

BpeSnap ReadBpeSnap(const CBlockPolicyEstimator& est)
{
    MallocGuard mg;
    size_t raw_sz = 0;
    FILE* mf = open_memstream(&mg.ptr, &raw_sz);
    AutoFile af{mf};
    est.Write(af);
    (void)af.fclose();
    SpanReader sr{std::as_bytes(std::span{mg.ptr, raw_sz})};
    BpeSnap snap;
    sr >> snap.version;
    sr >> snap.best_seen;
    sr >> snap.hist_first;
    sr >> snap.hist_best;
    sr >> Using<VectorFormatter<EncDoubleFmt>>(snap.buckets);
    ReadStatsSnap(sr, snap.med);
    ReadStatsSnap(sr, snap.shrt);
    ReadStatsSnap(sr, snap.lng);
    return snap;
}

std::vector<std::byte> SerializeBpe(const CBlockPolicyEstimator& est)
{
    MallocGuard mg;
    size_t raw_sz = 0;
    FILE* mf = open_memstream(&mg.ptr, &raw_sz);
    AutoFile af{mf};
    est.Write(af);
    (void)af.fclose();
    std::vector<std::byte> out(raw_sz);
    if (raw_sz > 0) std::memcpy(out.data(), mg.ptr, raw_sz);
    return out;
}

std::vector<std::byte> SerializeMpe(const MemPoolFeeRateEstimator& mpe)
{
    MallocGuard mg;
    size_t raw_sz = 0;
    FILE* mf = open_memstream(&mg.ptr, &raw_sz);
    AutoFile af{mf};
    mpe.Write(af);
    (void)af.fclose();
    std::vector<std::byte> out(raw_sz);
    if (raw_sz > 0) std::memcpy(out.data(), mg.ptr, raw_sz);
    return out;
}

bool LoadBpe(CBlockPolicyEstimator& est, const std::vector<std::byte>& data)
{
    FILE* f = fmemopen(const_cast<std::byte*>(data.data()), data.size(), "rb");
    AutoFile af{f};
    bool ok = est.Read(af);
    (void)af.fclose();
    return ok;
}

bool LoadMpe(MemPoolFeeRateEstimator& mpe, const std::vector<std::byte>& data)
{
    FILE* f = fmemopen(const_cast<std::byte*>(data.data()), data.size(), "rb");
    AutoFile af{f};
    bool ok = mpe.Read(af);
    (void)af.fclose();
    return ok;
}

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             const std::vector<CAmount>& out_vals, int32_t version, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = 0;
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

CTransactionRef MakeHeavyTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& main_spk,
                            const CScript& pad_spk, CAmount fee, size_t pad_outs, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    CAmount pad_val = 1000;
    CAmount main_val = parent->vout[out_idx].nValue - fee - static_cast<CAmount>(pad_outs) * pad_val;
    tx.vout.emplace_back(main_val, main_spk);
    for (size_t i = 0; i < pad_outs; ++i) {
        tx.vout.emplace_back(pad_val, pad_spk);
    }
    uint256 sighash = SignatureHash(parent->vout[out_idx].scriptPubKey, tx, 0, SIGHASH_ALL,
                                    parent->vout[out_idx].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

CTransactionRef MakeMultiInTx(const CTransactionRef& parent, const std::vector<uint32_t>& out_idxs,
                              const CScript& out_spk, CAmount fee, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(out_idxs.size());
    CAmount total_in = 0;
    for (size_t i = 0; i < out_idxs.size(); ++i) {
        tx.vin[i].prevout = COutPoint(parent->GetHash(), out_idxs[i]);
        tx.vin[i].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        total_in += parent->vout[out_idxs[i]].nValue;
    }
    tx.vout.emplace_back(total_in - fee, out_spk);
    for (size_t i = 0; i < out_idxs.size(); ++i) {
        uint256 sighash = SignatureHash(parent->vout[out_idxs[i]].scriptPubKey, tx, i, SIGHASH_ALL,
                                        parent->vout[out_idxs[i]].nValue, SigVersion::BASE);
        std::vector<unsigned char> sig;
        if (!key.Sign(sighash, sig)) std::abort();
        sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        tx.vin[i].scriptSig = CScript() << sig;
    }
    return MakeTransactionRef(tx);
}

struct Observed {
    std::string tip;
    int est_best_h{0};
    bool tx_m_mp{false};
    bool tx_m_tr{false};
    bool tx_m_conf{false};
    bool tx_m_fail{false};
    bool tx_a_mp{false};
    bool tx_a_tr{false};
    bool tx_a_conf{false};
    bool tx_c_mp{false};
    bool tx_c_tr{false};
    bool tx_c_fail{false};
    int mp_win_tip_h{0};
    std::vector<int> mp_win_heights;
    bool mp_win_match{false};
    std::string mp_health;
    std::string mp_persist_ok;
    bool tx_z_prio{false};
    bool tx_z_mp{false};
    bool tx_z_tr{false};
    bool zero_fr_rec{false};
    bool tx_h_mp{false};
    bool tx_h_tr{false};
    bool tx_h_deprio{false};
    bool tx_h_fail{false};
    bool tx_r1_mp{false};
    bool tx_r1_tr{false};
    bool tx_r1_fail{false};
    bool tx_r2_mp{false};
    bool tx_r2_tr{false};
    bool tp_mp{false};
    bool tc1_mp{false};
    bool tc2_mp{false};
    bool pkg_any_tr{false};
    std::string last_res;
};

struct Harness : TestChain100Setup {
    CScript spk;
    CScript pad_spk;
    std::unique_ptr<FeeRateEstimatorManager> est_man;
    std::vector<std::byte> init_bpe_bytes;
    std::vector<std::byte> init_mpe_bytes;

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    int base_height{0};
    uint32_t block_tag{1};

    CBlockIndex* blkA1_idx{nullptr};
    CBlockIndex* blkB1_idx{nullptr};
    CBlockIndex* blkB2_idx{nullptr};
    CBlockIndex* blkC1_idx{nullptr};
    CBlockIndex* blkC2_idx{nullptr};
    CBlockIndex* blkE1_idx{nullptr};
    CBlockIndex* blkE2_idx{nullptr};
    CBlockIndex* pol1_idx{nullptr};
    CBlockIndex* pol2_idx{nullptr};

    uint256 blkA1_hash;
    uint256 blkB1_hash;
    uint256 blkB2_hash;
    uint256 blkC2_hash;
    uint256 blkE2_hash;
    uint256 pol1_hash;
    uint256 pol2_hash;

    CTransactionRef fund_tx;

    CTransactionRef tx_m;
    CTransactionRef tx_a;
    CTransactionRef tx_a2;
    CTransactionRef tx_a3;
    CTransactionRef tx_a_alt;
    CTransactionRef tx_c;

    CTransactionRef tx_z;
    CTransactionRef tx_h;
    CAmount tx_h_fee{16000};
    CTransactionRef tx_r1;
    CTransactionRef tx_r2;
    CTransactionRef tx_tp;
    CTransactionRef tx_tc1;
    CTransactionRef tx_tc2;

    unsigned int bucket_m{0};
    unsigned int bucket_c{0};
    unsigned int bucket_h{0};
    unsigned int bucket_r1{0};

    std::string mp_persist_ok{"none"};
    std::string last_res{"none"};

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = false, .setup_validation_interface = true}}
    {
        spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        pad_spk = CScript() << OP_0 << std::vector<unsigned char>(20, 0x42);

        std::vector<CAmount> outs18(18, 2 * COIN);
        fund_tx = MakeSignedTx(m_coinbase_txns[0], 0, spk, outs18, 2, coinbaseKey);

        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, spk, true);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            SetTimeSec(m_node.chainman->ActiveChain().Tip()->GetBlockTime());
        }
        m_node.mempool->SetLoadTried(true);

        est_man = std::make_unique<FeeRateEstimatorManager>(
            fs::path{}, false, fs::path{}, *m_node.mempool, *m_node.chainman);
        m_node.validation_signals->RegisterValidationInterface(est_man.get());

        for (int w = 0; w < 5; ++w) {
            CTransactionRef wt1 = MakeHeavyTx(fund_tx, 2 * w, spk, pad_spk, 95000, 3000, coinbaseKey);
            CTransactionRef wt2 = MakeHeavyTx(fund_tx, 2 * w + 1, spk, pad_spk, 95000, 3000, coinbaseKey);
            {
                LOCK(cs_main);
                if (AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), wt1, GetTime(), false, false).m_result_type != MempoolAcceptResult::ResultType::VALID) std::abort();
                if (AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), wt2, GetTime(), false, false).m_result_type != MempoolAcceptResult::ResultType::VALID) std::abort();
            }
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
            CBlock blk;
            {
                LOCK(cs_main);
                blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), {wt1, wt2});
            }
            SetTimeSec(blk.nTime);
            bool new_blk = false;
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk) || !new_blk) std::abort();
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }

        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            base_height = base_tip->nHeight;
            SetTimeSec(base_tip->GetBlockTime());
        }

        init_bpe_bytes = SerializeBpe(*est_man->m_block_policy_estimator);
        init_mpe_bytes = SerializeMpe(*est_man->m_mempool_estimator);

        tx_m = MakeSignedTx(fund_tx, 10, spk, {2 * COIN - 2000}, 2, coinbaseKey);
        tx_a = MakeHeavyTx(fund_tx, 11, spk, pad_spk, 190000, 3000, coinbaseKey);
        tx_a2 = MakeHeavyTx(fund_tx, 12, spk, pad_spk, 190000, 3000, coinbaseKey);
        tx_a3 = MakeHeavyTx(fund_tx, 13, spk, pad_spk, 190000, 3000, coinbaseKey);
        tx_a_alt = MakeMultiInTx(fund_tx, {11, 12, 13}, spk, 5000, coinbaseKey);
        tx_c = MakeSignedTx(tx_a, 0, spk, {tx_a->vout[0].nValue - 10000}, 2, coinbaseKey);

        tx_z = MakeSignedTx(fund_tx, 14, spk, {2 * COIN}, 2, coinbaseKey);
        tx_h = MakeSignedTx(fund_tx, 15, spk, {2 * COIN - tx_h_fee}, 2, coinbaseKey);
        tx_r1 = MakeSignedTx(fund_tx, 16, spk, {2 * COIN - 1000}, 2, coinbaseKey);
        tx_r2 = MakeSignedTx(fund_tx, 16, spk, {2 * COIN - 5000}, 2, coinbaseKey);
        tx_tp = MakeSignedTx(fund_tx, 17, spk, {1 * COIN, 1 * COIN}, TRUC_VERSION, coinbaseKey);
        tx_tc1 = MakeSignedTx(tx_tp, 0, spk, {1 * COIN - 4000}, TRUC_VERSION, coinbaseKey);
        tx_tc2 = MakeSignedTx(tx_tp, 1, spk, {1 * COIN - 20000}, TRUC_VERSION, coinbaseKey);

        auto bucket_for = [&](const CTransactionRef& tx, CAmount fee) -> unsigned int {
            int64_t vsz = GetVirtualTransactionSize(*tx);
            CFeeRate fr(fee, vsz);
            LOCK(est_man->m_block_policy_estimator->m_cs_fee_estimator);
            return est_man->m_block_policy_estimator->bucketMap.lower_bound(static_cast<double>(fr.GetFeePerK()))->second;
        };
        bucket_m = bucket_for(tx_m, 2000);
        bucket_c = bucket_for(tx_c, 10000);
        bucket_h = bucket_for(tx_h, tx_h_fee);
        bucket_r1 = bucket_for(tx_r1, 1000);
    }

    ~Harness()
    {
        if (m_node.validation_signals && est_man) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
            m_node.validation_signals->UnregisterValidationInterface(est_man.get());
        }
        est_man.reset();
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
        for (const auto& tx : {tx_tc2, tx_tc1, tx_tp, tx_r2, tx_r1, tx_h, tx_z, tx_c, tx_a_alt, tx_a3, tx_a2, tx_a, tx_m}) {
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
            m_node.mempool->ClearPrioritisation(tx->GetHash());
        }
        m_node.mempool->rollingMinimumFeeRate = 0.0;
        m_node.mempool->blockSinceLastRollingFeeBump = false;
    }

    void Reset()
    {
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        if (est_man) {
            m_node.validation_signals->UnregisterValidationInterface(est_man.get());
            est_man.reset();
        }
        BlockValidationState state;
        for (CBlockIndex* idx : {blkA1_idx, blkB1_idx, blkC1_idx, blkE1_idx, pol1_idx}) {
            if (idx != nullptr) {
                m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
            }
        }
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        blkA1_idx = blkB1_idx = blkB2_idx = blkC1_idx = blkC2_idx = blkE1_idx = blkE2_idx = pol1_idx = pol2_idx = nullptr;
        blkA1_hash.SetNull();
        blkB1_hash.SetNull();
        blkB2_hash.SetNull();
        blkC2_hash.SetNull();
        blkE2_hash.SetNull();
        pol1_hash.SetNull();
        pol2_hash.SetNull();
        ClearMempool();
        SetTimeSec(base_tip->GetBlockTime());
        est_man = std::make_unique<FeeRateEstimatorManager>(
            fs::path{}, false, fs::path{}, *m_node.mempool, *m_node.chainman);
        LoadBpe(*est_man->m_block_policy_estimator, init_bpe_bytes);
        LoadMpe(*est_man->m_mempool_estimator, init_mpe_bytes);
        m_node.validation_signals->RegisterValidationInterface(est_man.get());
        mp_persist_ok = "none";
        last_res = "none";
    }

    bool Submit(const CTransactionRef& tx)
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx, GetTime(), false, false);
        return res.m_result_type == MempoolAcceptResult::ResultType::VALID;
    }

    bool Mine(const CBlock& blk)
    {
        bool new_blk = false;
        bool ok = m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk);
        return ok && new_blk;
    }

    void SubmitTxM()
    {
        last_res = Submit(tx_m) ? "txm_ok" : "rej";
    }

    void SubmitTxA()
    {
        bool ok = Submit(tx_a);
        ok = Submit(tx_a2) && ok;
        ok = Submit(tx_a3) && ok;
        last_res = ok ? "ok" : "rej";
    }

    void MineBlkA1()
    {
        std::vector<CTransactionRef> txs;
        if (m_node.mempool->exists(tx_a->GetHash())) {
            txs = {tx_a, tx_a2, tx_a3};
        }
        CBlock blk;
        {
            LOCK(cs_main);
            blk = BuildBlockOn(base_tip, txs);
        }
        SetTimeSec(blk.nTime);
        const bool mined = Mine(blk);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            blkA1_hash = blk.GetHash();
            blkA1_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkA1_hash);
        }
        mp_persist_ok = "none";
        last_res = mined ? "ok" : "rej";
    }

    void SubmitTxC()
    {
        last_res = Submit(tx_c) ? "ok" : "rej";
    }

    void InvalidateBlkA1()
    {
        BlockValidationState state;
        const bool ok = m_node.chainman->ActiveChainstate().InvalidateBlock(state, blkA1_idx);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        SetTimeSec(base_tip->GetBlockTime());
        mp_persist_ok = "none";
        last_res = ok ? "inv_ok" : "rej";
    }

    void MineBlkB1AfterInv()
    {
        std::vector<CTransactionRef> txs;
        if (m_node.mempool->exists(tx_m->GetHash())) txs.push_back(tx_m);
        if (m_node.mempool->exists(tx_a->GetHash())) {
            txs.push_back(tx_a);
            txs.push_back(tx_a2);
            txs.push_back(tx_a3);
        }
        CBlock blk;
        {
            LOCK(cs_main);
            blk = BuildBlockOn(base_tip, txs);
        }
        SetTimeSec(blk.nTime);
        const bool mined = Mine(blk);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            blkB1_hash = blk.GetHash();
            blkB1_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkB1_hash);
        }
        mp_persist_ok = "none";
        last_res = mined ? "ok" : "rej";
    }

    void ReorgToB1B2()
    {
        std::vector<CTransactionRef> b1_txs;
        if (m_node.mempool->exists(tx_m->GetHash())) b1_txs.push_back(tx_m);
        bool a_conf = false;
        {
            LOCK(cs_main);
            a_conf = m_node.chainman->ActiveChainstate().CoinsTip().HaveCoin(COutPoint(tx_a->GetHash(), 0));
        }
        if (a_conf) {
            b1_txs.push_back(tx_a);
            b1_txs.push_back(tx_a2);
            b1_txs.push_back(tx_a3);
        }
        CBlock b1;
        {
            LOCK(cs_main);
            b1 = BuildBlockOn(base_tip, b1_txs);
        }
        SetTimeSec(b1.nTime);
        bool mined = Mine(b1);
        CBlock b2;
        {
            LOCK(cs_main);
            blkB1_idx = m_node.chainman->m_blockman.LookupBlockIndex(b1.GetHash());
            b2 = BuildBlockOn(blkB1_idx, {});
        }
        SetTimeSec(b2.nTime);
        mined = Mine(b2) && mined;
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            blkB2_hash = b2.GetHash();
            blkB2_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkB2_hash);
        }
        mp_persist_ok = "none";
        last_res = mined ? "ok" : "rej";
    }

    void ReorgToC1C2()
    {
        std::vector<CTransactionRef> c1_txs;
        c1_txs.push_back(tx_a_alt);
        if (m_node.mempool->exists(tx_m->GetHash())) c1_txs.push_back(tx_m);
        CBlock c1;
        {
            LOCK(cs_main);
            c1 = BuildBlockOn(base_tip, c1_txs);
        }
        SetTimeSec(c1.nTime);
        bool mined = Mine(c1);
        CBlock c2;
        {
            LOCK(cs_main);
            blkC1_idx = m_node.chainman->m_blockman.LookupBlockIndex(c1.GetHash());
            c2 = BuildBlockOn(blkC1_idx, {});
        }
        SetTimeSec(c2.nTime);
        mined = Mine(c2) && mined;
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            blkC2_hash = c2.GetHash();
            blkC2_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkC2_hash);
        }
        mp_persist_ok = "none";
        last_res = mined ? "ok" : "rej";
    }

    void ReorgToEmptyE1E2()
    {
        CBlock e1;
        {
            LOCK(cs_main);
            e1 = BuildBlockOn(base_tip, {});
        }
        SetTimeSec(e1.nTime);
        bool mined = Mine(e1);
        CBlock e2;
        {
            LOCK(cs_main);
            blkE1_idx = m_node.chainman->m_blockman.LookupBlockIndex(e1.GetHash());
            e2 = BuildBlockOn(blkE1_idx, {});
        }
        SetTimeSec(e2.nTime);
        mined = Mine(e2) && mined;
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            blkE2_hash = e2.GetHash();
            blkE2_idx = m_node.chainman->m_blockman.LookupBlockIndex(blkE2_hash);
        }
        mp_persist_ok = "none";
        last_res = mined ? "ok" : "rej";
    }

    void FlushUnconf()
    {
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        est_man->m_block_policy_estimator->FlushUnconfirmed();
        last_res = "flushed";
    }

    void CheckMpPersist()
    {
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        auto bytes = SerializeMpe(*est_man->m_mempool_estimator);
        MemPoolFeeRateEstimator tmp{fs::path{}, *m_node.mempool, *m_node.chainman};
        bool ok = LoadMpe(tmp, bytes);
        if (ok) {
            const auto src = est_man->m_mempool_estimator->GetPrevBlockData();
            const auto dst = tmp.GetPrevBlockData();
            if (dst.size() != src.size() || tmp.GetMempoolHealth() != est_man->m_mempool_estimator->GetMempoolHealth()) {
                ok = false;
            } else {
                for (size_t i = 0; i < src.size(); ++i) {
                    if (dst[i].m_height != src[i].m_height ||
                        dst[i].m_removed_block_txs_weight != src[i].m_removed_block_txs_weight ||
                        dst[i].m_block_weight != src[i].m_block_weight ||
                        dst[i].m_removed_block_txs_weight > dst[i].m_block_weight) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        mp_persist_ok = ok ? "ok" : "fail";
        last_res = ok ? "ok" : "rej";
    }

    void PrioritiseTxZ()
    {
        m_node.mempool->PrioritiseTransaction(tx_z->GetHash(), 10000);
        last_res = "ok";
    }

    void SubmitTxZ()
    {
        last_res = Submit(tx_z) ? "ok" : "z_rej";
    }

    void SubmitTxH()
    {
        last_res = Submit(tx_h) ? "ok" : "rej";
    }

    void DeprioritiseTxH()
    {
        m_node.mempool->PrioritiseTransaction(tx_h->GetHash(), -tx_h_fee);
        last_res = "ok";
    }

    void TrimMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        size_t cur = m_node.mempool->DynamicMemoryUsage();
        if (cur > 0) {
            m_node.mempool->TrimToSize(cur - 1);
        }
        last_res = "trim_ok";
    }

    void SubmitTxR1()
    {
        last_res = Submit(tx_r1) ? "ok" : "rej";
    }

    void SubmitTxR2()
    {
        last_res = Submit(tx_r2) ? "rbf_ok" : "rej";
    }

    void SubmitTruc1P1C()
    {
        LOCK(cs_main);
        Package pkg{tx_tp, tx_tc1};
        auto pres = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, pkg, false, std::nullopt);
        last_res = pres.m_state.IsValid() ? "pkg_ok" : "rej";
    }

    void SubmitTrucSib()
    {
        last_res = Submit(tx_tc2) ? "sib_evict" : "sib_rej";
    }

    void MineEmptyPolicyBlk()
    {
        CBlock blk;
        {
            LOCK(cs_main);
            blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), {});
        }
        SetTimeSec(blk.nTime);
        const bool mined = Mine(blk);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            pol1_hash = blk.GetHash();
            pol1_idx = m_node.chainman->m_blockman.LookupBlockIndex(pol1_hash);
        }
        last_res = mined ? "ok" : "rej";
    }

    void MinePolicyBlk()
    {
        std::vector<CTransactionRef> txs;
        for (const auto& tx : {tx_z, tx_h, tx_r1, tx_r2, tx_tp, tx_tc1, tx_tc2}) {
            if (m_node.mempool->exists(tx->GetHash())) txs.push_back(tx);
        }
        CBlock blk;
        bool from_base = false;
        {
            LOCK(cs_main);
            const CBlockIndex* cur = m_node.chainman->ActiveChain().Tip();
            from_base = (cur->GetBlockHash() == base_hash);
            blk = BuildBlockOn(cur, txs);
        }
        SetTimeSec(blk.nTime);
        const bool mined = Mine(blk);
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        {
            LOCK(cs_main);
            if (from_base) {
                pol1_hash = blk.GetHash();
                pol1_idx = m_node.chainman->m_blockman.LookupBlockIndex(pol1_hash);
            } else {
                pol2_hash = blk.GetHash();
                pol2_idx = m_node.chainman->m_blockman.LookupBlockIndex(pol2_hash);
            }
        }
        last_res = mined ? "ok" : "rej";
    }

    Observed Observe()
    {
        m_node.validation_signals->SyncWithValidationInterfaceQueue();
        Observed o;

        uint256 tip_hash;
        bool a1_failed = false;
        {
            LOCK(cs_main);
            tip_hash = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
            a1_failed = blkA1_idx != nullptr && (blkA1_idx->nStatus & BLOCK_FAILED_VALID);
            const auto& coins = m_node.chainman->ActiveChainstate().CoinsTip();
            o.tx_m_conf = coins.HaveCoin(COutPoint(tx_m->GetHash(), 0));
            o.tx_a_conf = coins.HaveCoin(COutPoint(tx_a->GetHash(), 0));
        }

        {
            const auto& bpe = *est_man->m_block_policy_estimator;
            LOCK(bpe.m_cs_fee_estimator);
            o.est_best_h = static_cast<int>(bpe.nBestSeenHeight) - base_height;
            o.tx_m_tr = bpe.mapMemPoolTxs.contains(tx_m->GetHash());
            o.tx_a_tr = bpe.mapMemPoolTxs.contains(tx_a->GetHash());
            o.tx_c_tr = bpe.mapMemPoolTxs.contains(tx_c->GetHash());
            o.tx_z_tr = bpe.mapMemPoolTxs.contains(tx_z->GetHash());
            o.tx_h_tr = bpe.mapMemPoolTxs.contains(tx_h->GetHash());
            o.tx_r1_tr = bpe.mapMemPoolTxs.contains(tx_r1->GetHash());
            o.tx_r2_tr = bpe.mapMemPoolTxs.contains(tx_r2->GetHash());
            o.pkg_any_tr = bpe.mapMemPoolTxs.contains(tx_tp->GetHash()) ||
                           bpe.mapMemPoolTxs.contains(tx_tc1->GetHash()) ||
                           bpe.mapMemPoolTxs.contains(tx_tc2->GetHash());
        }

        BpeSnap snap = ReadBpeSnap(*est_man->m_block_policy_estimator);
        o.tx_m_fail = (snap.shrt.fail_avg[0][bucket_m] > 0.0);
        o.tx_c_fail = (snap.shrt.fail_avg[0][bucket_c] > 0.0);
        o.tx_h_fail = (snap.shrt.fail_avg[0][bucket_h] > 0.0);
        o.tx_r1_fail = (snap.shrt.fail_avg[0][bucket_r1] > 0.0);
        o.zero_fr_rec = (snap.shrt.tx_ct_avg[0] > 0.0 && snap.shrt.feerate_avg[0] == 0.0);

        {
            const auto& mpe = *est_man->m_mempool_estimator;
            LOCK(mpe.cs);
            if (!mpe.m_prev_mined_blocks.empty()) {
                o.mp_win_tip_h = static_cast<int>(mpe.m_prev_mined_blocks.back().m_height) - base_height;
            }
            for (const auto& b : mpe.m_prev_mined_blocks) {
                o.mp_win_heights.push_back(static_cast<int>(b.m_height) - base_height);
            }
            o.mp_win_match = (mpe.m_mined_blocks_tip_hash == tip_hash);
        }
        o.mp_health = "insuff";
        switch (est_man->m_mempool_estimator->GetMempoolHealth()) {
        case MemPoolFeeRateEstimator::MempoolHealth::INSUFFICIENT_DATA:
            o.mp_health = "insuff";
            break;
        case MemPoolFeeRateEstimator::MempoolHealth::HEALTHY:
            o.mp_health = "healthy";
            break;
        case MemPoolFeeRateEstimator::MempoolHealth::LOW_COVERAGE:
            o.mp_health = "low_cov";
            break;
        }

        o.tip = "other";
        if (tip_hash == base_hash) {
            o.tip = a1_failed ? "base_inv" : "base";
        } else if (!blkA1_hash.IsNull() && tip_hash == blkA1_hash) {
            o.tip = "blkA1";
        } else if (!blkB1_hash.IsNull() && tip_hash == blkB1_hash) {
            o.tip = "blkB1";
        } else if (!blkB2_hash.IsNull() && tip_hash == blkB2_hash) {
            o.tip = "blkB2";
        } else if (!blkC2_hash.IsNull() && tip_hash == blkC2_hash) {
            o.tip = "blkC2";
        } else if (!blkE2_hash.IsNull() && tip_hash == blkE2_hash) {
            o.tip = "blkE2";
        } else if (!pol1_hash.IsNull() && tip_hash == pol1_hash) {
            o.tip = "pol1";
        } else if (!pol2_hash.IsNull() && tip_hash == pol2_hash) {
            o.tip = "pol2";
        }

        for (const auto& d : m_node.mempool->GetPrioritisedTransactions()) {
            if (d.txid == tx_z->GetHash() && d.delta > 0) o.tx_z_prio = true;
            if (d.txid == tx_h->GetHash() && d.delta < 0) o.tx_h_deprio = true;
        }

        o.tx_m_mp = m_node.mempool->exists(tx_m->GetHash());
        o.tx_a_mp = m_node.mempool->exists(tx_a->GetHash());
        o.tx_c_mp = m_node.mempool->exists(tx_c->GetHash());
        o.tx_z_mp = m_node.mempool->exists(tx_z->GetHash());
        o.tx_h_mp = m_node.mempool->exists(tx_h->GetHash());
        o.tx_r1_mp = m_node.mempool->exists(tx_r1->GetHash());
        o.tx_r2_mp = m_node.mempool->exists(tx_r2->GetHash());
        o.tp_mp = m_node.mempool->exists(tx_tp->GetHash());
        o.tc1_mp = m_node.mempool->exists(tx_tc1->GetHash());
        o.tc2_mp = m_node.mempool->exists(tx_tc2->GetHash());
        o.mp_persist_ok = mp_persist_ok;
        o.last_res = last_res;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "SubmitTxM") == 0) { SubmitTxM(); return true; }
        if (std::strcmp(act, "SubmitTxA") == 0) { SubmitTxA(); return true; }
        if (std::strcmp(act, "MineBlkA1") == 0) { MineBlkA1(); return true; }
        if (std::strcmp(act, "SubmitTxC") == 0) { SubmitTxC(); return true; }
        if (std::strcmp(act, "InvalidateBlkA1") == 0) { InvalidateBlkA1(); return true; }
        if (std::strcmp(act, "MineBlkB1AfterInv") == 0) { MineBlkB1AfterInv(); return true; }
        if (std::strcmp(act, "ReorgToB1B2") == 0) { ReorgToB1B2(); return true; }
        if (std::strcmp(act, "ReorgToC1C2") == 0) { ReorgToC1C2(); return true; }
        if (std::strcmp(act, "ReorgToEmptyE1E2") == 0) { ReorgToEmptyE1E2(); return true; }
        if (std::strcmp(act, "FlushUnconf") == 0) { FlushUnconf(); return true; }
        if (std::strcmp(act, "CheckMpPersist") == 0) { CheckMpPersist(); return true; }
        if (std::strcmp(act, "PrioritiseTxZ") == 0) { PrioritiseTxZ(); return true; }
        if (std::strcmp(act, "SubmitTxZ") == 0) { SubmitTxZ(); return true; }
        if (std::strcmp(act, "SubmitTxH") == 0) { SubmitTxH(); return true; }
        if (std::strcmp(act, "DeprioritiseTxH") == 0) { DeprioritiseTxH(); return true; }
        if (std::strcmp(act, "TrimMempool") == 0) { TrimMempool(); return true; }
        if (std::strcmp(act, "SubmitTxR1") == 0) { SubmitTxR1(); return true; }
        if (std::strcmp(act, "SubmitTxR2") == 0) { SubmitTxR2(); return true; }
        if (std::strcmp(act, "SubmitTruc1P1C") == 0) { SubmitTruc1P1C(); return true; }
        if (std::strcmp(act, "SubmitTrucSib") == 0) { SubmitTrucSib(); return true; }
        if (std::strcmp(act, "MineEmptyPolicyBlk") == 0) { MineEmptyPolicyBlk(); return true; }
        if (std::strcmp(act, "MinePolicyBlk") == 0) { MinePolicyBlk(); return true; }
        return false;
    }
};

struct VarIdx {
    int tip, estBestH, txMInMp, txMTracked, txMConf, txMFail;
    int txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail;
    int mpWinTipH, mpWin, mpWinMatch, mpHealth, mpPersistOk;
    int txZPrio, txZInMp, txZTracked, zeroFeerateRec;
    int txHInMp, txHTracked, txHDeprio, txHFail;
    int txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked;
    int tpInMp, tc1InMp, tc2InMp, pkgAnyTracked, lastRes;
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
        tlac_common::global_tmp().ensure("feereorg_tlac");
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
    if (g_nvars > 64) std::abort();

    g_v.tip = tlac_common::var_index("tip");
    g_v.estBestH = tlac_common::var_index("estBestH");
    g_v.txMInMp = tlac_common::var_index("txMInMp");
    g_v.txMTracked = tlac_common::var_index("txMTracked");
    g_v.txMConf = tlac_common::var_index("txMConf");
    g_v.txMFail = tlac_common::var_index("txMFail");
    g_v.txAInMp = tlac_common::var_index("txAInMp");
    g_v.txATracked = tlac_common::var_index("txATracked");
    g_v.txAConf = tlac_common::var_index("txAConf");
    g_v.txCInMp = tlac_common::var_index("txCInMp");
    g_v.txCTracked = tlac_common::var_index("txCTracked");
    g_v.txCFail = tlac_common::var_index("txCFail");
    g_v.mpWinTipH = tlac_common::var_index("mpWinTipH");
    g_v.mpWin = tlac_common::var_index("mpWin");
    g_v.mpWinMatch = tlac_common::var_index("mpWinMatch");
    g_v.mpHealth = tlac_common::var_index("mpHealth");
    g_v.mpPersistOk = tlac_common::var_index("mpPersistOk");
    g_v.txZPrio = tlac_common::var_index("txZPrio");
    g_v.txZInMp = tlac_common::var_index("txZInMp");
    g_v.txZTracked = tlac_common::var_index("txZTracked");
    g_v.zeroFeerateRec = tlac_common::var_index("zeroFeerateRec");
    g_v.txHInMp = tlac_common::var_index("txHInMp");
    g_v.txHTracked = tlac_common::var_index("txHTracked");
    g_v.txHDeprio = tlac_common::var_index("txHDeprio");
    g_v.txHFail = tlac_common::var_index("txHFail");
    g_v.txR1InMp = tlac_common::var_index("txR1InMp");
    g_v.txR1Tracked = tlac_common::var_index("txR1Tracked");
    g_v.txR1Fail = tlac_common::var_index("txR1Fail");
    g_v.txR2InMp = tlac_common::var_index("txR2InMp");
    g_v.txR2Tracked = tlac_common::var_index("txR2Tracked");
    g_v.tpInMp = tlac_common::var_index("tpInMp");
    g_v.tc1InMp = tlac_common::var_index("tc1InMp");
    g_v.tc2InMp = tlac_common::var_index("tc2InMp");
    g_v.pkgAnyTracked = tlac_common::var_index("pkgAnyTracked");
    g_v.lastRes = tlac_common::var_index("lastRes");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 64> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    int m_ebh = tlac_common::as_i32(vs[g_v.estBestH]);
    bool m_mm = tlac_common::as_bool(vs[g_v.txMInMp]);
    bool m_mt = tlac_common::as_bool(vs[g_v.txMTracked]);
    bool m_mc = tlac_common::as_bool(vs[g_v.txMConf]);
    bool m_mf = tlac_common::as_bool(vs[g_v.txMFail]);
    bool m_am = tlac_common::as_bool(vs[g_v.txAInMp]);
    bool m_at = tlac_common::as_bool(vs[g_v.txATracked]);
    bool m_ac = tlac_common::as_bool(vs[g_v.txAConf]);
    bool m_cm = tlac_common::as_bool(vs[g_v.txCInMp]);
    bool m_ct = tlac_common::as_bool(vs[g_v.txCTracked]);
    bool m_cf = tlac_common::as_bool(vs[g_v.txCFail]);
    int m_mwh = tlac_common::as_i32(vs[g_v.mpWinTipH]);
    std::vector<int> m_win_heights;
    for (size_t i = 1, n = tlac_v_len(vs[g_v.mpWin]); i <= n; ++i) {
        m_win_heights.push_back(static_cast<int>(tlac_common::rec_int(tlac_common::fcn_get_int(vs[g_v.mpWin], static_cast<int64_t>(i)), "h")));
    }
    bool m_mwm = tlac_common::as_bool(vs[g_v.mpWinMatch]);
    std::string m_mh = tlac_common::as_str(vs[g_v.mpHealth]);
    std::string m_mp = tlac_common::as_str(vs[g_v.mpPersistOk]);
    bool m_zp = tlac_common::as_bool(vs[g_v.txZPrio]);
    bool m_zm = tlac_common::as_bool(vs[g_v.txZInMp]);
    bool m_zt = tlac_common::as_bool(vs[g_v.txZTracked]);
    bool m_zfr = tlac_common::as_bool(vs[g_v.zeroFeerateRec]);
    bool m_hm = tlac_common::as_bool(vs[g_v.txHInMp]);
    bool m_ht = tlac_common::as_bool(vs[g_v.txHTracked]);
    bool m_hd = tlac_common::as_bool(vs[g_v.txHDeprio]);
    bool m_hf = tlac_common::as_bool(vs[g_v.txHFail]);
    bool m_r1m = tlac_common::as_bool(vs[g_v.txR1InMp]);
    bool m_r1t = tlac_common::as_bool(vs[g_v.txR1Tracked]);
    bool m_r1f = tlac_common::as_bool(vs[g_v.txR1Fail]);
    bool m_r2m = tlac_common::as_bool(vs[g_v.txR2InMp]);
    bool m_r2t = tlac_common::as_bool(vs[g_v.txR2Tracked]);
    bool m_tp = tlac_common::as_bool(vs[g_v.tpInMp]);
    bool m_tc1 = tlac_common::as_bool(vs[g_v.tc1InMp]);
    bool m_tc2 = tlac_common::as_bool(vs[g_v.tc2InMp]);
    bool m_pat = tlac_common::as_bool(vs[g_v.pkgAnyTracked]);
    std::string m_lr = tlac_common::as_str(vs[g_v.lastRes]);

    if (m_tip != c.tip || m_ebh != c.est_best_h ||
        m_mm != c.tx_m_mp || m_mt != c.tx_m_tr || m_mc != c.tx_m_conf || m_mf != c.tx_m_fail ||
        m_am != c.tx_a_mp || m_at != c.tx_a_tr || m_ac != c.tx_a_conf ||
        m_cm != c.tx_c_mp || m_ct != c.tx_c_tr || m_cf != c.tx_c_fail ||
        m_mwh != c.mp_win_tip_h || m_win_heights != c.mp_win_heights || m_mwm != c.mp_win_match || m_mh != c.mp_health || m_mp != c.mp_persist_ok ||
        m_zp != c.tx_z_prio || m_zm != c.tx_z_mp || m_zt != c.tx_z_tr || m_zfr != c.zero_fr_rec ||
        m_hm != c.tx_h_mp || m_ht != c.tx_h_tr || m_hd != c.tx_h_deprio || m_hf != c.tx_h_fail ||
        m_r1m != c.tx_r1_mp || m_r1t != c.tx_r1_tr || m_r1f != c.tx_r1_fail ||
        m_r2m != c.tx_r2_mp || m_r2t != c.tx_r2_tr ||
        m_tp != c.tp_mp || m_tc1 != c.tc1_mp || m_tc2 != c.tc2_mp || m_pat != c.pkg_any_tr ||
        m_lr != c.last_res) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "feereorg step %zu (%s): mismatch window=%zu/%zu "
            "model=(tip=%s ebh=%d M=%d%d%d%d A=%d%d%d C=%d%d%d mp=%d/%d/%s/%s Z=%d%d%d%d H=%d%d%d%d R=%d%d%d/%d%d P=%d%d%d/%d res=%s) "
            "core=(tip=%s ebh=%d M=%d%d%d%d A=%d%d%d C=%d%d%d mp=%d/%d/%s/%s Z=%d%d%d%d H=%d%d%d%d R=%d%d%d/%d%d P=%d%d%d/%d res=%s)",
            step, act, m_win_heights.size(), c.mp_win_heights.size(),
            m_tip.c_str(), m_ebh, (int)m_mm, (int)m_mt, (int)m_mc, (int)m_mf,
            (int)m_am, (int)m_at, (int)m_ac, (int)m_cm, (int)m_ct, (int)m_cf,
            m_mwh, (int)m_mwm, m_mh.c_str(), m_mp.c_str(),
            (int)m_zp, (int)m_zm, (int)m_zt, (int)m_zfr,
            (int)m_hm, (int)m_ht, (int)m_hd, (int)m_hf,
            (int)m_r1m, (int)m_r1t, (int)m_r1f, (int)m_r2m, (int)m_r2t,
            (int)m_tp, (int)m_tc1, (int)m_tc2, (int)m_pat, m_lr.c_str(),
            c.tip.c_str(), c.est_best_h, (int)c.tx_m_mp, (int)c.tx_m_tr, (int)c.tx_m_conf, (int)c.tx_m_fail,
            (int)c.tx_a_mp, (int)c.tx_a_tr, (int)c.tx_a_conf, (int)c.tx_c_mp, (int)c.tx_c_tr, (int)c.tx_c_fail,
            c.mp_win_tip_h, (int)c.mp_win_match, c.mp_health.c_str(), c.mp_persist_ok.c_str(),
            (int)c.tx_z_prio, (int)c.tx_z_mp, (int)c.tx_z_tr, (int)c.zero_fr_rec,
            (int)c.tx_h_mp, (int)c.tx_h_tr, (int)c.tx_h_deprio, (int)c.tx_h_fail,
            (int)c.tx_r1_mp, (int)c.tx_r1_tr, (int)c.tx_r1_fail, (int)c.tx_r2_mp, (int)c.tx_r2_tr,
            (int)c.tp_mp, (int)c.tc1_mp, (int)c.tc2_mp, (int)c.pkg_any_tr, c.last_res.c_str());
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
