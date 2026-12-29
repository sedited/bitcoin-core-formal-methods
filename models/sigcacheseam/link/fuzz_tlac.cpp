#include "../../../tools/fuzz_tlac_common.h"

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <mutex>
#include <shared_mutex>

#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <key.h>
#include <kernel/types.h>
#include <policy/packages.h>
#include <policy/policy.h>
#include <pow.h>
#include <primitives/block.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <sync.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/time.h>

#define private public
#define protected public
#include <cuckoocache.h>
#include <script/sigcache.h>
#undef protected
#undef private

#include <node/block_template_manager.h>
#include <node/blockstorage.h>
#include <node/chainstate.h>
#include <node/kernel_notifications.h>
#include <node/miner.h>
#include <test/util/setup_common.h>
#include <txmempool.h>
#include <validation.h>

#ifndef SIGCACHESEAM_MODE
#define SIGCACHESEAM_MODE "std_par"
#endif

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"sigcacheseam_fuzz_tlac"};
};

namespace {

constexpr size_t MAX_STEPS = 200;

std::vector<unsigned char> MakeHighSDer(const std::vector<unsigned char>& der)
{
    static constexpr std::array<unsigned char, 32> N = {
        0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
        0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
        0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B,
        0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41,
    };
    size_t r_len = der[3];
    size_t s_pos = 4 + r_len;
    size_t s_len = der[s_pos + 1];
    const unsigned char* s_ptr = der.data() + s_pos + 2;

    std::array<unsigned char, 32> s_val{};
    size_t copy_len = s_len;
    const unsigned char* src = s_ptr;
    if (copy_len == 33 && src[0] == 0x00) {
        ++src;
        --copy_len;
    }
    std::memcpy(s_val.data() + (32 - copy_len), src, copy_len);

    std::array<unsigned char, 32> s_high{};
    int borrow = 0;
    for (int i = 31; i >= 0; --i) {
        int diff = static_cast<int>(N[i]) - static_cast<int>(s_val[i]) - borrow;
        if (diff < 0) {
            diff += 256;
            borrow = 1;
        } else {
            borrow = 0;
        }
        s_high[i] = static_cast<unsigned char>(diff);
    }

    size_t first_nz = 0;
    while (first_nz < 31 && s_high[first_nz] == 0) {
        ++first_nz;
    }
    std::vector<unsigned char> s_enc;
    if (s_high[first_nz] & 0x80) {
        s_enc.push_back(0x00);
    }
    s_enc.insert(s_enc.end(), s_high.begin() + first_nz, s_high.end());

    std::vector<unsigned char> out;
    out.push_back(0x30);
    out.push_back(static_cast<unsigned char>(2 + r_len + 2 + s_enc.size()));
    out.push_back(0x02);
    out.push_back(static_cast<unsigned char>(r_len));
    out.insert(out.end(), der.begin() + 4, der.begin() + 4 + r_len);
    out.push_back(0x02);
    out.push_back(static_cast<unsigned char>(s_enc.size()));
    out.insert(out.end(), s_enc.begin(), s_enc.end());
    return out;
}

template <typename Cache>
std::string ProbeCuckoo(const Cache& c, const uint256& e)
{
    auto locs = c.compute_hashes(e);
    for (const uint32_t loc : locs) {
        if (c.table[loc] == e) {
            return c.collection_flags.bit_is_set(loc) ? "disc" : "kept";
        }
    }
    return "absent";
}

std::vector<const char*> ArgsForMode(const std::string& mode)
{
    if (mode == "flags") {
        return {"-acceptnonstdtxn=1", "-testactivationheight=dersig@103", "-minrelaytxfee=0.00000100", "-nodebuglogfile"};
    }
    return {"-acceptnonstdtxn=0", "-minrelaytxfee=0.00000100", "-nodebuglogfile"};
}

struct Observed {
    std::string tip;
    bool std_in_mp{false};
    bool his_in_mp{false};
    bool ch_in_mp{false};
    bool std_conf{false};
    bool his_conf{false};
    std::string sc_std_post;
    std::string sc_std_pre;
    std::string sc_his_post;
    std::string sc_tx2_post;
    std::string sc_ch_post;
    std::string sc_nonder_pre;
    std::string sig_std;
    std::string sig_his;
    std::string sig_tx2;
    std::string sig_ch;
    std::string sig_nonder;
    std::string last_res;
};

struct Harness : ChainTestingSetup {
    std::string mode;
    CKey key;
    CPubKey pubkey;
    CScript p2pk_spk;
    CScript p2wpkh_spk;
    CScript p2wpkh_code;

    script_verify_flags post_flags{SCRIPT_VERIFY_NONE};
    script_verify_flags pre_flags{SCRIPT_VERIFY_NONE};

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint32_t block_tag{1};

    CBlockIndex* blk_std_idx{nullptr};
    CBlockIndex* blk_his_idx{nullptr};
    CBlockIndex* blk_pre_idx{nullptr};
    CBlockIndex* blk_post_idx{nullptr};
    uint256 blk_std_hash;
    uint256 blk_his_hash;
    uint256 blk_pre_hash;
    uint256 blk_post_hash;

    CTransactionRef fund_tx;
    CTransactionRef tx_std;
    CTransactionRef tx_his;
    CTransactionRef tx_mall;
    CTransactionRef tx_child;
    CTransactionRef tx_2;
    CTransactionRef tx_nonder;

    uint256 sighash_std;
    std::vector<unsigned char> sig_std_raw;
    std::vector<unsigned char> sig_his_raw;
    uint256 sighash_child;
    std::vector<unsigned char> sig_child_raw;
    uint256 sighash_tx2;
    std::vector<unsigned char> sig_tx2_raw;
    uint256 sighash_nonder;
    std::vector<unsigned char> sig_nonder_raw;

    std::string last_res{"none"};

    explicit Harness(const std::string& m = SIGCACHESEAM_MODE)
        : ChainTestingSetup{
              ChainType::REGTEST,
              TestOpts{
                  .extra_args = ArgsForMode(m),
                  .setup_net = false,
                  .setup_validation_interface = false}},
          mode(m)
    {
        bool par = (mode == "std_par");
        if (!par) {
            m_node.block_template_manager.reset();
            m_node.chainman.reset();
            ChainstateManager::Options chainman_opts{
                .chainparams = Params(),
                .datadir = m_args.GetDataDirNet(),
                .check_block_index = 1,
                .notifications = *m_node.notifications,
                .signals = m_node.validation_signals.get(),
                .worker_threads_num = 0,
                .prevoutfetch_threads_num = 0,
            };
            const node::BlockManager::Options blockman_opts{
                .chainparams = chainman_opts.chainparams,
                .blocks_dir = m_args.GetBlocksDirPath(),
                .notifications = chainman_opts.notifications,
                .block_tree_db_params = DBParams{
                    .path = m_args.GetDataDirNet() / "blocks" / "index",
                    .cache_bytes = m_kernel_cache_sizes.block_tree_db,
                    .memory_only = true,
                    .wipe_data = false,
                },
            };
            m_node.chainman = std::make_unique<ChainstateManager>(*Assert(m_node.shutdown_signal), chainman_opts, blockman_opts);
            CreateBlockTemplateManager();
        }

        LoadVerifyActivateChainstate();

        constexpr std::array<unsigned char, 32> key_bytes = {
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
        key.Set(key_bytes.begin(), key_bytes.end(), true);
        pubkey = key.GetPubKey();
        p2pk_spk = CScript() << ToByteVector(pubkey) << OP_CHECKSIG;
        p2wpkh_spk = GetScriptForDestination(WitnessV0KeyHash(pubkey));
        p2wpkh_code = CScript() << OP_DUP << OP_HASH160 << ToByteVector(PKHash(pubkey)) << OP_EQUALVERIFY << OP_CHECKSIG;

        CTransactionRef cb0;
        for (int i = 0; i < COINBASE_MATURITY; ++i) {
            CBlock blk;
            {
                LOCK(cs_main);
                blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), {}, false, true);
            }
            SetMockTime(std::chrono::seconds{blk.nTime});
            bool new_blk = false;
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk) || !new_blk) std::abort();
            if (i == 0) cb0 = blk.vtx[0];
        }

        {
            CMutableTransaction mtx;
            mtx.version = 2;
            mtx.nLockTime = 0;
            mtx.vin.resize(1);
            mtx.vin[0].prevout = COutPoint(cb0->GetHash(), 0);
            mtx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            mtx.vout.emplace_back(2 * COIN, p2wpkh_spk);
            mtx.vout.emplace_back(2 * COIN, p2wpkh_spk);
            mtx.vout.emplace_back(2 * COIN, p2pk_spk);
            mtx.vout.emplace_back(2 * COIN, p2wpkh_spk);
            uint256 sh = SignatureHash(p2pk_spk, mtx, 0, SIGHASH_ALL, cb0->vout[0].nValue, SigVersion::BASE);
            std::vector<unsigned char> sig;
            if (!key.Sign(sh, sig)) std::abort();
            sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            mtx.vin[0].scriptSig = CScript() << sig;
            fund_tx = MakeTransactionRef(mtx);
        }

        {
            CBlock blk;
            {
                LOCK(cs_main);
                blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), {fund_tx}, false, true);
            }
            SetMockTime(std::chrono::seconds{blk.nTime});
            bool new_blk = false;
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk) || !new_blk) std::abort();
        }

        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
            SetMockTime(std::chrono::seconds{base_tip->GetBlockTime()});
            post_flags = m_node.chainman->m_all_consensus_script_flags;
            pre_flags = post_flags & ~script_verify_flags{SCRIPT_VERIFY_DERSIG};
        }

        BuildTransactions();
        Reset();
    }

    void BuildTransactions()
    {
        auto pub_bytes = ToByteVector(pubkey);

        {
            CMutableTransaction mtx;
            mtx.version = 2;
            mtx.nLockTime = 0;
            mtx.vin.resize(1);
            mtx.vin[0].prevout = COutPoint(fund_tx->GetHash(), 0);
            mtx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            mtx.vout.emplace_back(1 * COIN, p2wpkh_spk);
            mtx.vout.emplace_back(1 * COIN - 2000, p2wpkh_spk);

            sighash_std = SignatureHash(p2wpkh_code, mtx, 0, SIGHASH_ALL, fund_tx->vout[0].nValue, SigVersion::WITNESS_V0);
            if (!key.Sign(sighash_std, sig_std_raw)) std::abort();

            std::vector<unsigned char> sig_ht = sig_std_raw;
            sig_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            mtx.vin[0].scriptWitness = CScriptWitness({sig_ht, pub_bytes});
            tx_std = MakeTransactionRef(mtx);

            sig_his_raw = MakeHighSDer(sig_std_raw);
            std::vector<unsigned char> his_ht = sig_his_raw;
            his_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            CMutableTransaction mtx_his = mtx;
            mtx_his.vin[0].scriptWitness = CScriptWitness({his_ht, pub_bytes});
            tx_his = MakeTransactionRef(mtx_his);

            std::vector<unsigned char> bad_ht = sig_ht;
            bad_ht[6] ^= 0xFF;
            CMutableTransaction mtx_mall = mtx;
            mtx_mall.vin[0].scriptWitness = CScriptWitness({bad_ht, pub_bytes});
            tx_mall = MakeTransactionRef(mtx_mall);
        }

        {
            CMutableTransaction mtx;
            mtx.version = 2;
            mtx.nLockTime = 0;
            mtx.vin.resize(1);
            mtx.vin[0].prevout = COutPoint(tx_std->GetHash(), 0);
            mtx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            mtx.vout.emplace_back(1 * COIN - 2000, p2wpkh_spk);

            sighash_child = SignatureHash(p2wpkh_code, mtx, 0, SIGHASH_ALL, tx_std->vout[0].nValue, SigVersion::WITNESS_V0);
            if (!key.Sign(sighash_child, sig_child_raw)) std::abort();
            std::vector<unsigned char> sig_ht = sig_child_raw;
            sig_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            mtx.vin[0].scriptWitness = CScriptWitness({sig_ht, pub_bytes});
            tx_child = MakeTransactionRef(mtx);
        }

        {
            CMutableTransaction mtx;
            mtx.version = 2;
            mtx.nLockTime = 0;
            mtx.vin.resize(1);
            mtx.vin[0].prevout = COutPoint(fund_tx->GetHash(), 1);
            mtx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            mtx.vout.emplace_back(2 * COIN - 2000, p2wpkh_spk);

            sighash_tx2 = SignatureHash(p2wpkh_code, mtx, 0, SIGHASH_ALL, fund_tx->vout[1].nValue, SigVersion::WITNESS_V0);
            if (!key.Sign(sighash_tx2, sig_tx2_raw)) std::abort();
            std::vector<unsigned char> sig_ht = sig_tx2_raw;
            sig_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            mtx.vin[0].scriptWitness = CScriptWitness({sig_ht, pub_bytes});
            tx_2 = MakeTransactionRef(mtx);
        }

        {
            CMutableTransaction mtx;
            mtx.version = 2;
            mtx.nLockTime = 0;
            mtx.vin.resize(1);
            mtx.vin[0].prevout = COutPoint(fund_tx->GetHash(), 2);
            mtx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            mtx.vout.emplace_back(2 * COIN - 2000, p2pk_spk);

            sighash_nonder = SignatureHash(p2pk_spk, mtx, 0, SIGHASH_ALL, fund_tx->vout[2].nValue, SigVersion::BASE);
            if (!key.Sign(sighash_nonder, sig_nonder_raw)) std::abort();
            sig_nonder_raw.push_back(0x00);
            std::vector<unsigned char> sig_ht = sig_nonder_raw;
            sig_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            mtx.vin[0].scriptSig = CScript() << sig_ht;
            tx_nonder = MakeTransactionRef(mtx);
        }
    }

    CBlock BuildBlockOn(const CBlockIndex* parent, const std::vector<CTransactionRef>& txns, bool inflate_cb, bool grind_pow)
        EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        const auto& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = m_node.chainman->m_versionbitscache.ComputeBlockVersion(parent, consensus);
        block.hashPrevBlock = parent->GetBlockHash();
        block.nTime = std::max(parent->GetMedianTimePast() + 1, static_cast<int64_t>(parent->nTime) + 1);
        block.nBits = parent->nBits;
        block.nNonce = 0;

        CMutableTransaction cb;
        cb.version = 2;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        cb.vin[0].scriptSig = CScript() << static_cast<int64_t>(parent->nHeight + 1)
                                        << static_cast<int64_t>(block_tag++) << OP_0;
        CAmount reward = GetBlockSubsidy(parent->nHeight + 1, consensus);
        if (inflate_cb) reward += 10 * COIN;
        cb.vout.emplace_back(reward, p2pk_spk);

        block.vtx.push_back(MakeTransactionRef(cb));
        for (const auto& tx : txns) {
            block.vtx.push_back(tx);
        }
        m_node.chainman->GenerateCoinbaseCommitment(block, parent);
        block.hashMerkleRoot = BlockMerkleRoot(block);
        if (grind_pow) {
            while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) {
                ++block.nNonce;
            }
        }
        return block;
    }

    void ClearCaches()
    {
        {
            LOCK(cs_main);
            auto& sc = m_node.chainman->m_validation_cache.m_script_execution_cache;
            sc.table.clear();
            sc.epoch_flags.clear();
            sc.setup(4096);
        }
        {
            auto& sigc = m_node.chainman->m_validation_cache.m_signature_cache;
            std::unique_lock<std::shared_mutex> lock(sigc.cs_sigcache);
            sigc.setValid.table.clear();
            sigc.setValid.epoch_flags.clear();
            sigc.setValid.setup(4096);
        }
    }

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& tx : {tx_child, tx_std, tx_his, tx_2, tx_nonder}) {
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
        }
    }

    void Reset()
    {
        BlockValidationState state;
        for (CBlockIndex* idx : {blk_std_idx, blk_his_idx, blk_pre_idx, blk_post_idx}) {
            if (idx != nullptr) {
                m_node.chainman->ActiveChainstate().InvalidateBlock(state, idx);
            }
        }
        blk_std_idx = nullptr;
        blk_his_idx = nullptr;
        blk_pre_idx = nullptr;
        blk_post_idx = nullptr;
        blk_std_hash.SetNull();
        blk_his_hash.SetNull();
        blk_pre_hash.SetNull();
        blk_post_hash.SetNull();
        ClearMempool();
        ClearCaches();
        {
            LOCK(cs_main);
            SetMockTime(std::chrono::seconds{base_tip->GetBlockTime()});
        }
        last_res = "none";
    }

    std::string ProbeScriptCache(const CTransactionRef& tx, script_verify_flags flags)
        EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        auto& vc = m_node.chainman->m_validation_cache;
        uint256 entry;
        CSHA256 hasher = vc.ScriptExecutionCacheHasher();
        hasher.Write(UCharCast(tx->GetWitnessHash().begin()), 32)
              .Write(reinterpret_cast<const unsigned char*>(&flags), sizeof(flags))
              .Finalize(entry.begin());
        return ProbeCuckoo(vc.m_script_execution_cache, entry);
    }

    std::string ProbeSigCache(const uint256& sighash, const std::vector<unsigned char>& raw_sig)
    {
        auto& sigc = m_node.chainman->m_validation_cache.m_signature_cache;
        uint256 entry;
        sigc.ComputeEntryECDSA(entry, sighash, raw_sig, pubkey);
        std::shared_lock<std::shared_mutex> lock(sigc.cs_sigcache);
        return ProbeCuckoo(sigc.setValid, entry);
    }

    std::string TipName(const CBlockIndex* t) const
    {
        uint256 h = t->GetBlockHash();
        if (h == base_hash) return "base";
        if (!blk_std_hash.IsNull() && h == blk_std_hash) return "blkStd";
        if (!blk_his_hash.IsNull() && h == blk_his_hash) return "blkHiS";
        if (!blk_pre_hash.IsNull() && h == blk_pre_hash) return "blkPre";
        if (!blk_post_hash.IsNull() && h == blk_post_hash) return "blkPost";
        return "other";
    }

    void DoAtmpStd()
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx_std, GetTime(), false, false);
        last_res = (res.m_result_type == MempoolAcceptResult::ResultType::VALID) ? "atmp_ok" : ("err_" + res.m_state.GetRejectReason());
    }

    void DoTestAcceptStd()
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx_std, GetTime(), false, true);
        last_res = (res.m_result_type == MempoolAcceptResult::ResultType::VALID) ? "test_ok" : ("err_" + res.m_state.GetRejectReason());
    }

    void DoTestAcceptPkg()
    {
        LOCK(cs_main);
        auto res = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, {tx_std, tx_child}, true, {});
        last_res = res.m_state.IsValid() ? "pkg_test_ok" : ("err_" + res.m_state.GetRejectReason());
    }

    void DoSubmitPkg()
    {
        LOCK(cs_main);
        auto res = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, {tx_std, tx_child}, false, {});
        last_res = res.m_state.IsValid() ? "pkg_ok" : ("err_" + res.m_state.GetRejectReason());
    }

    void DoAtmpHiS()
    {
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx_his, GetTime(), false, false);
        if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
            last_res = "his_atmp_ok";
        } else if (res.m_state.GetRejectReason() == "txn-same-nonwitness-data-in-mempool") {
            last_res = "same_txid_rej";
        } else if (res.m_state.GetRejectReason() == "mempool-script-verify-flag-failed (Non-canonical signature: S value is unnecessarily high)") {
            last_res = "his_policy_rej";
        } else {
            last_res = "err_" + res.m_state.GetRejectReason();
        }
    }

    void DoTbv(const CTransactionRef& tx, bool inflate_cb, const std::string& ok_tag, const std::string& fail_tag, const std::string& fail_reason)
    {
        LOCK(cs_main);
        CBlock blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), {tx}, inflate_cb, false);
        BlockValidationState state = TestBlockValidity(m_node.chainman->ActiveChainstate(), blk, false, false);
        if (state.IsValid()) {
            last_res = ok_tag;
        } else if (state.GetRejectReason() == fail_reason) {
            last_res = fail_tag;
        } else {
            last_res = "err_" + state.GetRejectReason();
        }
    }

    bool ConfirmedInActiveChain(const CTransactionRef& tx) EXCLUSIVE_LOCKS_REQUIRED(cs_main)
    {
        auto coin = m_node.chainman->ActiveChainstate().CoinsTip().GetCoin(COutPoint(tx->GetHash(), 0));
        if (!coin) return false;
        const CBlockIndex* idx = m_node.chainman->ActiveChain()[static_cast<int>(coin->nHeight)];
        if (idx == nullptr) std::abort();
        CBlock blk;
        if (!m_node.chainman->m_blockman.ReadBlock(blk, *idx)) std::abort();
        for (const auto& btx : blk.vtx) {
            if (btx->GetWitnessHash() == tx->GetWitnessHash()) return true;
        }
        return false;
    }

    void DoConnectBlk(const CTransactionRef& tx, CBlockIndex*& out_idx, uint256& out_hash, const std::string& ok_tag)
    {
        CBlock blk;
        {
            LOCK(cs_main);
            std::vector<CTransactionRef> txns;
            if (tx) txns.push_back(tx);
            blk = BuildBlockOn(m_node.chainman->ActiveChain().Tip(), txns, false, true);
        }
        SetMockTime(std::chrono::seconds{blk.nTime});
        bool new_blk = false;
        if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_blk) || !new_blk) std::abort();
        {
            LOCK(cs_main);
            out_hash = blk.GetHash();
            out_idx = m_node.chainman->m_blockman.LookupBlockIndex(out_hash);
        }
        last_res = ok_tag;
    }

    void DoInvalidateTip()
    {
        CBlockIndex* cur_tip{nullptr};
        bool was_his{false};
        {
            LOCK(cs_main);
            cur_tip = m_node.chainman->ActiveChain().Tip();
            was_his = (!blk_his_hash.IsNull() && cur_tip->GetBlockHash() == blk_his_hash);
        }
        BlockValidationState state;
        m_node.chainman->ActiveChainstate().InvalidateBlock(state, cur_tip);
        if (was_his) {
            blk_his_idx = nullptr;
            blk_his_hash.SetNull();
        } else {
            blk_std_idx = nullptr;
            blk_std_hash.SetNull();
        }
        {
            LOCK2(cs_main, m_node.mempool->cs);
            if (!was_his) {
                last_res = m_node.mempool->exists(tx_std->GetWitnessHash()) ? "inv_resurrect" : "inv_drop_std";
            } else {
                last_res = m_node.mempool->exists(tx_his->GetWitnessHash()) ? "inv_resurrect_his" : "inv_drop_his";
            }
        }
    }

    Observed Observe()
    {
        Observed o;
        {
            LOCK2(cs_main, m_node.mempool->cs);
            const CBlockIndex* cur = m_node.chainman->ActiveChain().Tip();
            o.tip = TipName(cur);
            o.std_in_mp = m_node.mempool->exists(tx_std->GetWitnessHash());
            o.his_in_mp = m_node.mempool->exists(tx_his->GetWitnessHash());
            o.ch_in_mp = m_node.mempool->exists(tx_child->GetWitnessHash());
            o.std_conf = ConfirmedInActiveChain(tx_std);
            o.his_conf = ConfirmedInActiveChain(tx_his);
            o.sc_std_post = ProbeScriptCache(tx_std, post_flags);
            o.sc_std_pre = ProbeScriptCache(tx_std, pre_flags);
            o.sc_his_post = ProbeScriptCache(tx_his, post_flags);
            o.sc_tx2_post = ProbeScriptCache(tx_2, post_flags);
            o.sc_ch_post = ProbeScriptCache(tx_child, post_flags);
            o.sc_nonder_pre = ProbeScriptCache(tx_nonder, pre_flags);
        }
        o.sig_std = ProbeSigCache(sighash_std, sig_std_raw);
        o.sig_his = ProbeSigCache(sighash_std, sig_his_raw);
        o.sig_tx2 = ProbeSigCache(sighash_tx2, sig_tx2_raw);
        o.sig_ch = ProbeSigCache(sighash_child, sig_child_raw);
        o.sig_nonder = ProbeSigCache(sighash_nonder, sig_nonder_raw);
        o.last_res = last_res;
        return o;
    }

    bool ApplyAction(const char* act)
    {
        if (std::strcmp(act, "AtmpStd") == 0 || std::strcmp(act, "AtmpStdFlags") == 0) {
            DoAtmpStd();
            return true;
        }
        if (std::strcmp(act, "TestAcceptStd") == 0) {
            DoTestAcceptStd();
            return true;
        }
        if (std::strcmp(act, "TestAcceptPkg") == 0 || std::strcmp(act, "TestAcceptPkgFlags") == 0) {
            DoTestAcceptPkg();
            return true;
        }
        if (std::strcmp(act, "SubmitPkg") == 0) {
            DoSubmitPkg();
            return true;
        }
        if (std::strcmp(act, "AtmpHiS") == 0 || std::strcmp(act, "AtmpHiSFlags") == 0) {
            DoAtmpHiS();
            return true;
        }
        if (std::strcmp(act, "TbvStd") == 0 || std::strcmp(act, "TbvStdFlags") == 0) {
            DoTbv(tx_std, false, "tbv_std_ok", "tbv_std_rej", "");
            return true;
        }
        if (std::strcmp(act, "TbvHiS") == 0) {
            DoTbv(tx_his, false, "tbv_his_ok", "tbv_his_rej", "");
            return true;
        }
        if (std::strcmp(act, "TbvMall") == 0) {
            DoTbv(tx_mall, false, "tbv_mall_ok", "tbv_mall_rej", "block-script-verify-flag-failed (Script evaluated without error but finished with a false/empty top stack element)");
            return true;
        }
        if (std::strcmp(act, "TbvBadCbWithTx2") == 0) {
            DoTbv(tx_2, true, "tbv_bad_cb_ok", "tbv_bad_cb", "bad-cb-amount");
            return true;
        }
        if (std::strcmp(act, "TbvNonDer") == 0) {
            DoTbv(tx_nonder, false, "tbv_nonder_ok", "tbv_nonder_rej", "block-script-verify-flag-failed (Non-canonical DER signature)");
            return true;
        }
        if (std::strcmp(act, "ConnectBlkStd") == 0) {
            DoConnectBlk(tx_std, blk_std_idx, blk_std_hash, "conn_std");
            return true;
        }
        if (std::strcmp(act, "ConnectBlkHiS") == 0) {
            DoConnectBlk(tx_his, blk_his_idx, blk_his_hash, "conn_his");
            return true;
        }
        if (std::strcmp(act, "InvalidateTip") == 0) {
            DoInvalidateTip();
            return true;
        }
        if (std::strcmp(act, "MineEmptyPre") == 0) {
            DoConnectBlk(nullptr, blk_pre_idx, blk_pre_hash, "mine_pre");
            return true;
        }
        if (std::strcmp(act, "MineEmptyPost") == 0) {
            DoConnectBlk(nullptr, blk_post_idx, blk_post_hash, "mine_post");
            return true;
        }
        return false;
    }
};

struct VarIdx {
    int tip;
    int stdInMp, hisInMp, chInMp;
    int scStdPost, scStdPre, scHisPost, scTx2Post, scChPost, scNonDerPre;
    int sigStd, sigHis, sigTx2, sigCh, sigNonDer;
    int lastRes;
};

Harness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

void reset_harness()
{
    if (++g_reset_count >= HARNESS_REFRESH_PERIOD) {
        delete g_core;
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
    delete g_core;
    g_core = nullptr;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    g_core = new Harness();

    tlac_common::init_model();
    if (tlac_fuzz_nvars() > 64) std::abort();

    g_v.tip = tlac_common::var_index("tip");
    g_v.stdInMp = tlac_common::var_index("stdInMp");
    g_v.hisInMp = tlac_common::var_index("hisInMp");
    g_v.chInMp = tlac_common::var_index("chInMp");
    g_v.scStdPost = tlac_common::var_index("scStdPost");
    g_v.scStdPre = tlac_common::var_index("scStdPre");
    g_v.scHisPost = tlac_common::var_index("scHisPost");
    g_v.scTx2Post = tlac_common::var_index("scTx2Post");
    g_v.scChPost = tlac_common::var_index("scChPost");
    g_v.scNonDerPre = tlac_common::var_index("scNonDerPre");
    g_v.sigStd = tlac_common::var_index("sigStd");
    g_v.sigHis = tlac_common::var_index("sigHis");
    g_v.sigTx2 = tlac_common::var_index("sigTx2");
    g_v.sigCh = tlac_common::var_index("sigCh");
    g_v.sigNonDer = tlac_common::var_index("sigNonDer");
    g_v.lastRes = tlac_common::var_index("lastRes");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 64> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    bool m_sm = tlac_common::as_bool(vs[g_v.stdInMp]);
    bool m_hm = tlac_common::as_bool(vs[g_v.hisInMp]);
    bool m_cm = tlac_common::as_bool(vs[g_v.chInMp]);
    bool m_sc = (m_tip == "blkStd");
    bool m_hc = (m_tip == "blkHiS");
    std::string m_sc_sp = tlac_common::as_str(vs[g_v.scStdPost]);
    std::string m_sc_spr = tlac_common::as_str(vs[g_v.scStdPre]);
    std::string m_sc_hp = tlac_common::as_str(vs[g_v.scHisPost]);
    std::string m_sc_t2 = tlac_common::as_str(vs[g_v.scTx2Post]);
    std::string m_sc_ch = tlac_common::as_str(vs[g_v.scChPost]);
    std::string m_sc_nd = tlac_common::as_str(vs[g_v.scNonDerPre]);
    std::string m_sg_s = tlac_common::as_str(vs[g_v.sigStd]);
    std::string m_sg_h = tlac_common::as_str(vs[g_v.sigHis]);
    std::string m_sg_t2 = tlac_common::as_str(vs[g_v.sigTx2]);
    std::string m_sg_ch = tlac_common::as_str(vs[g_v.sigCh]);
    std::string m_sg_nd = tlac_common::as_str(vs[g_v.sigNonDer]);
    std::string m_lr = tlac_common::as_str(vs[g_v.lastRes]);

    if (m_tip != c.tip || m_sm != c.std_in_mp || m_hm != c.his_in_mp || m_cm != c.ch_in_mp ||
        m_sc != c.std_conf || m_hc != c.his_conf ||
        m_sc_sp != c.sc_std_post || m_sc_spr != c.sc_std_pre || m_sc_hp != c.sc_his_post ||
        m_sc_t2 != c.sc_tx2_post || m_sc_ch != c.sc_ch_post || m_sc_nd != c.sc_nonder_pre ||
        m_sg_s != c.sig_std || m_sg_h != c.sig_his || m_sg_t2 != c.sig_tx2 ||
        m_sg_ch != c.sig_ch || m_sg_nd != c.sig_nonder || m_lr != c.last_res) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "sigcacheseam step %zu (%s): mismatch "
                                     "model=(tip=%s mp=%d%d%d conf=%d%d sc=%s/%s/%s/%s/%s/%s sig=%s/%s/%s/%s/%s res=%s) "
                                     "core=(tip=%s mp=%d%d%d conf=%d%d sc=%s/%s/%s/%s/%s/%s sig=%s/%s/%s/%s/%s res=%s)",
                                     step, act,
                                     m_tip.c_str(), (int)m_sm, (int)m_hm, (int)m_cm, (int)m_sc, (int)m_hc,
                                     m_sc_sp.c_str(), m_sc_spr.c_str(), m_sc_hp.c_str(), m_sc_t2.c_str(), m_sc_ch.c_str(), m_sc_nd.c_str(),
                                     m_sg_s.c_str(), m_sg_h.c_str(), m_sg_t2.c_str(), m_sg_ch.c_str(), m_sg_nd.c_str(), m_lr.c_str(),
                                     c.tip.c_str(), (int)c.std_in_mp, (int)c.his_in_mp, (int)c.ch_in_mp, (int)c.std_conf, (int)c.his_conf,
                                     c.sc_std_post.c_str(), c.sc_std_pre.c_str(), c.sc_his_post.c_str(), c.sc_tx2_post.c_str(), c.sc_ch_post.c_str(), c.sc_nonder_pre.c_str(),
                                     c.sig_std.c_str(), c.sig_his.c_str(), c.sig_tx2.c_str(), c.sig_ch.c_str(), c.sig_nonder.c_str(), c.last_res.c_str());
    }
    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    reset_harness();
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    if (!g_core->ApplyAction(act)) {
        tlac_common::mismatch(false, "unknown action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(check_refinement(g_core->Observe(), step_idx, act, false));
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
            reset_harness();
            check_refinement(g_core->Observe(), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) {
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
