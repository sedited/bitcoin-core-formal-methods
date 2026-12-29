#include "../../../tools/fuzz_tlac_common.h"

#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <coins.h>
#include <consensus/amount.h>
#include <consensus/validation.h>
#include <crypto/sha256.h>
#include <key.h>
#include <node/context.h>
#include <primitives/transaction.h>
#include <pubkey.h>
#include <script/interpreter.h>
#include <script/script.h>
#include <script/solver.h>
#include <script/verify_flags.h>
#include <sync.h>
#include <uint256.h>
#include <util/chaintype.h>

#define private public
#define protected public
#include <cuckoocache.h>
#include <script/sigcache.h>
#undef protected
#undef private

#include <test/util/setup_common.h>
#include <txmempool.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <functional>
#include <memory>

std::atomic<bool> g_count_on{false};
std::atomic<int> g_script_runs{0};
std::atomic<int> g_sig_checks{0};
std::atomic<int> g_sig_verifies{0};

extern "C" bool __real__Z12VerifyScriptRK7CScriptS1_PK14CScriptWitness19script_verify_flagsRK20BaseSignatureCheckerP13ScriptError_t(
    const CScript&, const CScript&, const CScriptWitness*, script_verify_flags, const BaseSignatureChecker&, ScriptError*);
extern "C" bool __wrap__Z12VerifyScriptRK7CScriptS1_PK14CScriptWitness19script_verify_flagsRK20BaseSignatureCheckerP13ScriptError_t(
    const CScript& sig, const CScript& spk, const CScriptWitness* wit, script_verify_flags flags, const BaseSignatureChecker& checker, ScriptError* err)
{
    if (g_count_on.load()) ++g_script_runs;
    return __real__Z12VerifyScriptRK7CScriptS1_PK14CScriptWitness19script_verify_flagsRK20BaseSignatureCheckerP13ScriptError_t(sig, spk, wit, flags, checker, err);
}

extern "C" bool __real__ZNK34GenericTransactionSignatureCheckerI12CTransactionE19CheckECDSASignatureERKSt6vectorIhSaIhEES6_RK7CScript10SigVersion(
    const GenericTransactionSignatureChecker<CTransaction>*, const std::vector<unsigned char>&, const std::vector<unsigned char>&, const CScript&, SigVersion);
extern "C" bool __wrap__ZNK34GenericTransactionSignatureCheckerI12CTransactionE19CheckECDSASignatureERKSt6vectorIhSaIhEES6_RK7CScript10SigVersion(
    const GenericTransactionSignatureChecker<CTransaction>* self, const std::vector<unsigned char>& sig, const std::vector<unsigned char>& pk, const CScript& code, SigVersion sv)
{
    if (g_count_on.load()) ++g_sig_checks;
    return __real__ZNK34GenericTransactionSignatureCheckerI12CTransactionE19CheckECDSASignatureERKSt6vectorIhSaIhEES6_RK7CScript10SigVersion(self, sig, pk, code, sv);
}

extern "C" bool __real__ZNK7CPubKey6VerifyERK7uint256RKSt6vectorIhSaIhEE(const CPubKey*, const uint256&, const std::vector<unsigned char>&);
extern "C" bool __wrap__ZNK7CPubKey6VerifyERK7uint256RKSt6vectorIhSaIhEE(const CPubKey* self, const uint256& hash, const std::vector<unsigned char>& sig)
{
    if (g_count_on.load()) ++g_sig_verifies;
    return __real__ZNK7CPubKey6VerifyERK7uint256RKSt6vectorIhSaIhEE(self, hash, sig);
}

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"valcache_fuzz_tlac"};
};

namespace {

constexpr bool UNION_MODE{VALCACHE_UNION != 0};
constexpr size_t MAX_STEPS{16};

CScript MakeThreeBranchScript(const CPubKey& pk)
{
    CScript s;
    s << OP_IF
      << ToByteVector(pk) << OP_CHECKSIG
      << OP_ELSE
      << OP_IF
      << ToByteVector(pk) << OP_CHECKSIG
      << OP_ELSE
      << OP_FALSE
      << OP_ENDIF
      << OP_ENDIF;
    return s;
}

CScript MakeP2WSH(const CScript& witness_script)
{
    uint256 h;
    CSHA256().Write(witness_script.data(), witness_script.size()).Finalize(h.begin());
    return CScript() << OP_0 << ToByteVector(h);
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

enum class WitKind { NORMAL, MALLEATED, FAIL };

struct BuiltTx {
    CTransactionRef tx;
    std::array<uint256, 2> sighashes;
    std::array<std::vector<unsigned char>, 2> der_sigs;
    std::array<uint256, 2> sig_entries;
    uint256 script_cache_entry_pre;
    uint256 script_cache_entry_post;
};

struct ObsState {
    bool in_mp{false};
    std::array<std::string, 5> sc{};
    std::array<std::string, 6> sig{};
    std::string epoch{"post"};
    std::string stage{"none"};
    int scripts_run{0};
    int sig_checks{0};
    int sig_misses{0};

    bool operator==(const ObsState&) const = default;
};

TestOpts MakeOpts()
{
    TestOpts o{};
    o.setup_net = false;
    o.setup_validation_interface = false;
    o.min_validation_cache = false;
    if (UNION_MODE) {
        o.extra_args = {"-testactivationheight=dersig@103", "-nodebuglogfile"};
    } else {
        o.extra_args = {"-nodebuglogfile"};
    }
    return o;
}

struct Harness : public TestChain100Setup {
    std::array<CKey, 2> keys;
    std::array<CPubKey, 2> pubkeys;
    std::array<CScript, 2> wscripts;
    std::array<CScript, 2> spks;
    std::array<COutPoint, 2> utxos;
    CAmount utxo_val{100000};
    script_verify_flags flags_pre{SCRIPT_VERIFY_NONE};
    script_verify_flags flags_post{SCRIPT_VERIFY_NONE};
    uint256 pre_tip_hash;
    uint256 post_blk1_hash;
    CBlockIndex* connected_idx{nullptr};
    uint64_t block_tag{0};
    bool at_post{false};
    BuiltTx tx_honest;
    BuiltTx tx_malleated;
    BuiltTx tx_fail0;
    BuiltTx tx_fail1;
    BuiltTx tx_lowfee;
    BuiltTx tx_rbf_low;

    Harness() : TestChain100Setup{ChainType::REGTEST, MakeOpts()}
    {
        for (int i = 0; i < 2; ++i) {
            std::array<unsigned char, 32> priv{};
            priv[31] = static_cast<unsigned char>(i + 1);
            keys[static_cast<size_t>(i)].Set(priv.begin(), priv.end(), true);
            pubkeys[static_cast<size_t>(i)] = keys[static_cast<size_t>(i)].GetPubKey();
            wscripts[static_cast<size_t>(i)] = MakeThreeBranchScript(pubkeys[static_cast<size_t>(i)]);
            spks[static_cast<size_t>(i)] = MakeP2WSH(wscripts[static_cast<size_t>(i)]);
        }

        const CTransaction& cb = *m_coinbase_txns[0];
        CMutableTransaction fund;
        fund.version = 2;
        fund.vin.resize(1);
        fund.vin[0].prevout = COutPoint(cb.GetHash(), 0);
        fund.vin[0].nSequence = CTxIn::SEQUENCE_FINAL;
        fund.vout.resize(3);
        fund.vout[0] = CTxOut(utxo_val, spks[0]);
        fund.vout[1] = CTxOut(utxo_val, spks[1]);
        fund.vout[2] = CTxOut(cb.vout[0].nValue - 2 * utxo_val - 10000, GetScriptForDestination(PKHash(coinbaseKey.GetPubKey())));
        uint256 fhash = SignatureHash(cb.vout[0].scriptPubKey, fund, 0, SIGHASH_ALL, cb.vout[0].nValue, SigVersion::BASE);
        std::vector<unsigned char> fsig;
        if (!coinbaseKey.Sign(fhash, fsig)) std::abort();
        fsig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        fund.vin[0].scriptSig = CScript() << fsig;
        CScript cb_spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CreateAndProcessBlock({fund}, cb_spk, false);

        utxos[0] = COutPoint(fund.GetHash(), 0);
        utxos[1] = COutPoint(fund.GetHash(), 1);

        {
            LOCK(cs_main);
            pre_tip_hash = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
            flags_pre = GetBlockScriptFlags(*m_node.chainman->ActiveChain().Tip(), *m_node.chainman);
            flags_post = flags_pre;
        }

        if (UNION_MODE) {
            CBlock b1 = CreateAndProcessBlock({}, UniqueSpk(), false);
            CreateAndProcessBlock({}, UniqueSpk(), false);
            post_blk1_hash = b1.GetHash();
            {
                LOCK(cs_main);
                flags_post = GetBlockScriptFlags(*m_node.chainman->ActiveChain().Tip(), *m_node.chainman);
            }
            if (flags_pre == flags_post) std::abort();
            at_post = true;
            RevertToPre();
        } else {
            at_post = true;
        }

        tx_honest = BuildTx(10000, 0, WitKind::NORMAL, WitKind::NORMAL);
        tx_malleated = BuildTx(10000, 0, WitKind::MALLEATED, WitKind::MALLEATED);
        if (tx_honest.tx->GetHash() != tx_malleated.tx->GetHash()) std::abort();
        if (tx_honest.tx->GetWitnessHash() == tx_malleated.tx->GetWitnessHash()) std::abort();
        if (tx_honest.sig_entries[0] != tx_malleated.sig_entries[0]) std::abort();
        if (tx_honest.sig_entries[1] != tx_malleated.sig_entries[1]) std::abort();

        tx_fail0 = BuildTx(10000, 1, WitKind::FAIL, WitKind::NORMAL);
        tx_fail1 = BuildTx(10000, 2, WitKind::NORMAL, WitKind::FAIL);
        tx_lowfee = BuildTx(1, 3, WitKind::NORMAL, WitKind::FAIL);
        tx_rbf_low = BuildTx(5000, 4, WitKind::NORMAL, WitKind::FAIL);
    }

    CScript UniqueSpk()
    {
        ++block_tag;
        return CScript() << CScriptNum(static_cast<int64_t>(block_tag)) << OP_DROP << OP_TRUE;
    }

    uint256 ComputeScriptCacheKey(const CTransaction& tx, script_verify_flags flags) const
    {
        uint256 key;
        CSHA256 hasher = m_node.chainman->m_validation_cache.ScriptExecutionCacheHasher();
        hasher.Write(UCharCast(tx.GetWitnessHash().begin()), 32)
            .Write(reinterpret_cast<const unsigned char*>(&flags), sizeof(flags))
            .Finalize(key.begin());
        return key;
    }

    BuiltTx BuildTx(CAmount fee, uint32_t locktime, WitKind w0, WitKind w1) const
    {
        CMutableTransaction mtx;
        mtx.version = 2;
        mtx.nLockTime = locktime;
        mtx.vin.resize(2);
        for (int i = 0; i < 2; ++i) {
            mtx.vin[static_cast<size_t>(i)].prevout = utxos[static_cast<size_t>(i)];
            mtx.vin[static_cast<size_t>(i)].nSequence = 0xfffffffdU;
        }
        CScript dest = CScript() << OP_0 << std::vector<unsigned char>(20, 0x22);
        mtx.vout.emplace_back(2 * utxo_val - fee, dest);

        PrecomputedTransactionData txdata;
        std::vector<CTxOut> spent{CTxOut(utxo_val, spks[0]), CTxOut(utxo_val, spks[1])};
        txdata.Init(mtx, std::move(spent));

        BuiltTx res;
        std::array<WitKind, 2> kinds{w0, w1};
        for (int i = 0; i < 2; ++i) {
            size_t idx = static_cast<size_t>(i);
            uint256 sighash = SignatureHash(wscripts[idx], mtx, static_cast<unsigned int>(i), SIGHASH_ALL, utxo_val, SigVersion::WITNESS_V0, &txdata);
            std::vector<unsigned char> der_sig;
            if (!keys[idx].Sign(sighash, der_sig)) std::abort();
            res.sighashes[idx] = sighash;
            res.der_sigs[idx] = der_sig;
            m_node.chainman->m_validation_cache.m_signature_cache.ComputeEntryECDSA(res.sig_entries[idx], sighash, der_sig, pubkeys[idx]);

            std::vector<unsigned char> sig_with_ht = der_sig;
            sig_with_ht.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            std::vector<unsigned char> ws_bytes(wscripts[idx].begin(), wscripts[idx].end());
            CScriptWitness& wit = mtx.vin[idx].scriptWitness;
            if (kinds[idx] == WitKind::NORMAL) {
                wit = CScriptWitness{std::vector<std::vector<unsigned char>>{sig_with_ht, {0x01}, ws_bytes}};
            } else if (kinds[idx] == WitKind::MALLEATED) {
                wit = CScriptWitness{std::vector<std::vector<unsigned char>>{sig_with_ht, {0x01}, {}, ws_bytes}};
            } else {
                wit = CScriptWitness{std::vector<std::vector<unsigned char>>{{}, {}, ws_bytes}};
            }
        }
        res.tx = MakeTransactionRef(std::move(mtx));
        res.script_cache_entry_pre = ComputeScriptCacheKey(*res.tx, flags_pre);
        res.script_cache_entry_post = ComputeScriptCacheKey(*res.tx, flags_post);
        return res;
    }

    void RecomputeCacheKeys(BuiltTx& btx)
    {
        auto& sc = m_node.chainman->m_validation_cache.m_signature_cache;
        for (size_t i = 0; i < 2; ++i) {
            sc.ComputeEntryECDSA(btx.sig_entries[i], btx.sighashes[i], btx.der_sigs[i], pubkeys[i]);
        }
        btx.script_cache_entry_pre = ComputeScriptCacheKey(*btx.tx, flags_pre);
        btx.script_cache_entry_post = ComputeScriptCacheKey(*btx.tx, flags_post);
    }

    void RecomputeAllCacheKeys()
    {
        RecomputeCacheKeys(tx_honest);
        RecomputeCacheKeys(tx_malleated);
        RecomputeCacheKeys(tx_fail0);
        RecomputeCacheKeys(tx_fail1);
        RecomputeCacheKeys(tx_lowfee);
        RecomputeCacheKeys(tx_rbf_low);
    }

    void RevertToPre()
    {
        if (!UNION_MODE || !at_post) return;
        CBlockIndex* idx = nullptr;
        {
            LOCK(cs_main);
            idx = m_node.chainman->m_blockman.LookupBlockIndex(post_blk1_hash);
        }
        BlockValidationState st;
        m_node.chainman->ActiveChainstate().InvalidateBlock(st, idx);
        m_node.chainman->ActiveChainstate().ActivateBestChain(st);
        at_post = false;
    }

    void AdvanceToPost()
    {
        if (!UNION_MODE || at_post) return;
        CBlock b1 = CreateAndProcessBlock({}, UniqueSpk(), false);
        CreateAndProcessBlock({}, UniqueSpk(), false);
        post_blk1_hash = b1.GetHash();
        at_post = true;
    }

    void WipeSigCacheByFlooding()
    {
        auto& sc = m_node.chainman->m_validation_cache.m_signature_cache;
        uint64_t nonce = 1;
        while (sc.Get(tx_honest.sig_entries[0], false) ||
               sc.Get(tx_honest.sig_entries[1], false) ||
               sc.Get(tx_fail0.sig_entries[1], false) ||
               sc.Get(tx_fail1.sig_entries[0], false) ||
               sc.Get(tx_lowfee.sig_entries[0], false) ||
               sc.Get(tx_rbf_low.sig_entries[0], false)) {
            for (int k = 0; k < 256; ++k) {
                uint256 dummy;
                CSHA256().Write(reinterpret_cast<const unsigned char*>(&nonce), sizeof(nonce)).Finalize(dummy.begin());
                ++nonce;
                sc.Set(dummy);
            }
            if (nonce >= 1000000ULL) std::abort();
        }
    }

    void ResetBehaviour()
    {
        if (connected_idx != nullptr) {
            BlockValidationState st;
            m_node.chainman->ActiveChainstate().InvalidateBlock(st, connected_idx);
            connected_idx = nullptr;
        }
        {
            LOCK2(cs_main, m_node.mempool->cs);
            m_node.mempool->removeRecursive(*tx_honest.tx, MemPoolRemovalReason::BLOCK);
        }
        RevertToPre();
        std::destroy_at(&m_node.chainman->m_validation_cache);
        std::construct_at(&m_node.chainman->m_validation_cache, 65536, 4096);
        RecomputeAllCacheKeys();
    }

    std::string MapStage(const MempoolAcceptResult& r) const
    {
        if (r.m_result_type == MempoolAcceptResult::ResultType::VALID) return "accept";
        const std::string& reason = r.m_state.GetRejectReason();
        if (reason == "min relay fee not met") return "precheck";
        if (reason == "insufficient fee") return "rbf";
        if (reason == "txn-already-in-mempool") return "dup";
        if (reason.rfind("mempool-script-verify-flag-failed", 0) == 0) return "script";
        return reason;
    }

    std::string ProbeScEntry(const BuiltTx& btx) const
    {
        auto& sec = m_node.chainman->m_validation_cache.m_script_execution_cache;
        std::string s_pre = ProbeCuckoo(sec, btx.script_cache_entry_pre);
        if (s_pre != "absent") return s_pre;
        return ProbeCuckoo(sec, btx.script_cache_entry_post);
    }

    std::string ProbeSigEntry(const uint256& e) const
    {
        auto& sc = m_node.chainman->m_validation_cache.m_signature_cache;
        std::shared_lock<std::shared_mutex> lock(sc.cs_sigcache);
        return ProbeCuckoo(sc.setValid, e);
    }

    ObsState Observe(const std::string& stage)
    {
        LOCK(cs_main);
        ObsState obs;
        obs.in_mp = m_node.mempool->exists(tx_honest.tx->GetHash());
        obs.sc = {
            ProbeScEntry(tx_honest),
            ProbeScEntry(tx_fail0),
            ProbeScEntry(tx_fail1),
            ProbeScEntry(tx_lowfee),
            ProbeScEntry(tx_rbf_low),
        };
        obs.sig = {
            ProbeSigEntry(tx_honest.sig_entries[0]),
            ProbeSigEntry(tx_honest.sig_entries[1]),
            ProbeSigEntry(tx_fail0.sig_entries[1]),
            ProbeSigEntry(tx_fail1.sig_entries[0]),
            ProbeSigEntry(tx_lowfee.sig_entries[0]),
            ProbeSigEntry(tx_rbf_low.sig_entries[0]),
        };
        obs.epoch = UNION_MODE ? (at_post ? "post" : "pre") : "post";
        obs.stage = stage;
        return obs;
    }

    ObsState RunSubmit(const BuiltTx& btx)
    {
        MempoolAcceptResult res = [&]() {
            LOCK(cs_main);
            return AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), btx.tx, 1700000000, false, false);
        }();
        return Observe(MapStage(res));
    }

    ObsState RunConnectBlock(const BuiltTx& btx)
    {
        CBlock blk = CreateBlock({CMutableTransaction(*btx.tx)}, UniqueSpk());
        bool new_block = false;
        g_script_runs = 0;
        g_sig_checks = 0;
        g_sig_verifies = 0;
        g_count_on = true;
        if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, &new_block) || !new_block) std::abort();
        g_count_on = false;
        std::string stage{"block_rejected"};
        {
            LOCK(cs_main);
            CBlockIndex* tip = m_node.chainman->ActiveChain().Tip();
            if (tip->GetBlockHash() == blk.GetHash()) {
                stage = "block";
                connected_idx = tip;
            }
        }
        ObsState obs = Observe(stage);
        obs.scripts_run = g_script_runs.load();
        obs.sig_checks = g_sig_checks.load();
        obs.sig_misses = g_sig_verifies.load();
        return obs;
    }
};

struct VarIdx {
    int inMempool, scriptCache, sigCache, scriptDisc, sigDisc, flagEpoch;
    int lastStage, scriptsRun, sigChecks, sigMisses;
};

Harness* g_core = nullptr;
VarIdx g_v;

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
    tlac_common::cleanup_pid_tmp();
}

Harness& get_core()
{
    if (!g_core) {
        (void)tlac_common::init_pid_tmp("valcache_fuzz_tlac");
        g_core = new Harness();
    }
    return *g_core;
}

ObsState ExtractModel(const tlac_v* vs)
{
    using namespace tlac_common;
    static constexpr std::array<const char*, 5> TX_NAMES{"honest", "fail0", "fail1", "lowfee", "rbf_low"};
    static constexpr std::array<const char*, 6> SIG_NAMES{"h0", "h1", "f0_1", "f1_0", "lf_0", "rbf_0"};
    ObsState obs;
    obs.in_mp = as_bool(vs[g_v.inMempool]);
    for (size_t i = 0; i < TX_NAMES.size(); ++i) {
        bool in = set_contains_str(vs[g_v.scriptCache], TX_NAMES[i]);
        if (!in) obs.sc[i] = "absent";
        else obs.sc[i] = set_contains_str(vs[g_v.scriptDisc], TX_NAMES[i]) ? "disc" : "kept";
    }
    for (size_t i = 0; i < SIG_NAMES.size(); ++i) {
        bool in = set_contains_str(vs[g_v.sigCache], SIG_NAMES[i]);
        if (!in) obs.sig[i] = "absent";
        else obs.sig[i] = set_contains_str(vs[g_v.sigDisc], SIG_NAMES[i]) ? "disc" : "kept";
    }
    obs.epoch = as_str(vs[g_v.flagEpoch]);
    obs.stage = as_str(vs[g_v.lastStage]);
    obs.scripts_run = as_i32(vs[g_v.scriptsRun]);
    obs.sig_checks = as_i32(vs[g_v.sigChecks]);
    obs.sig_misses = as_i32(vs[g_v.sigMisses]);
    return obs;
}

ObsState RunAction(Harness& h, const char* act_name)
{
    std::string op = act_name ? act_name : "";
    if (op == "ActSubmitHonest") return h.RunSubmit(h.tx_honest);
    if (op == "ActSubmitFail0") return h.RunSubmit(h.tx_fail0);
    if (op == "ActSubmitFail1") return h.RunSubmit(h.tx_fail1);
    if (op == "ActSubmitLowFee") return h.RunSubmit(h.tx_lowfee);
    if (op == "ActSubmitRbfLow") return h.RunSubmit(h.tx_rbf_low);
    if (op == "ActWipeSigCache") {
        h.WipeSigCacheByFlooding();
        return h.Observe("none");
    }
    if (op == "ActAdvanceFlagsEpoch") {
        h.AdvanceToPost();
        return h.Observe("none");
    }
    if (op == "ActConnectBlockHonest") return h.RunConnectBlock(h.tx_honest);
    if (op == "ActConnectBlockMalleated") return h.RunConnectBlock(h.tx_malleated);
    std::fprintf(stderr, "valcache unknown action: %s\n", op.c_str());
    std::abort();
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.inMempool = tlac_common::var_index("inMempool");
    g_v.scriptCache = tlac_common::var_index("scriptCache");
    g_v.sigCache = tlac_common::var_index("sigCache");
    g_v.scriptDisc = tlac_common::var_index("scriptDisc");
    g_v.sigDisc = tlac_common::var_index("sigDisc");
    g_v.flagEpoch = tlac_common::var_index("flagEpoch");
    g_v.lastStage = tlac_common::var_index("lastStage");
    g_v.scriptsRun = tlac_common::var_index("scriptsRun");
    g_v.sigChecks = tlac_common::var_index("sigChecks");
    g_v.sigMisses = tlac_common::var_index("sigMisses");
}

int bfs_reset_cb(void* raw, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    Harness& h = get_core();
    h.ResetBehaviour();
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    bool ok = (h.Observe("none") == ExtractModel(vs.data()));
    if (!ok) std::fprintf(stderr, "valcache init mismatch\n");
    return c->record_check(ok);
}

int bfs_step_cb(void* raw, const char* act_name, size_t step_idx, size_t)
{
    auto* c = static_cast<tlac_common::BfsStats*>(raw);
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    ObsState c_obs = RunAction(get_core(), act_name);
    ObsState m_obs = ExtractModel(vs.data());
    bool ok = (c_obs == m_obs);
    if (!ok) {
        std::fprintf(stderr, "valcache mismatch step %zu (%s): core_stage=%s model_stage=%s runs=%d/%d checks=%d/%d misses=%d/%d mp=%d/%d sc=%s,%s,%s,%s,%s/%s,%s,%s,%s,%s sig=%s,%s,%s,%s,%s,%s/%s,%s,%s,%s,%s,%s\n",
                     step_idx, act_name ? act_name : "", c_obs.stage.c_str(), m_obs.stage.c_str(), c_obs.scripts_run, m_obs.scripts_run, c_obs.sig_checks, m_obs.sig_checks, c_obs.sig_misses, m_obs.sig_misses, c_obs.in_mp, m_obs.in_mp,
                     c_obs.sc[0].c_str(), c_obs.sc[1].c_str(), c_obs.sc[2].c_str(), c_obs.sc[3].c_str(), c_obs.sc[4].c_str(),
                     m_obs.sc[0].c_str(), m_obs.sc[1].c_str(), m_obs.sc[2].c_str(), m_obs.sc[3].c_str(), m_obs.sc[4].c_str(),
                     c_obs.sig[0].c_str(), c_obs.sig[1].c_str(), c_obs.sig[2].c_str(), c_obs.sig[3].c_str(), c_obs.sig[4].c_str(), c_obs.sig[5].c_str(),
                     m_obs.sig[0].c_str(), m_obs.sig[1].c_str(), m_obs.sig[2].c_str(), m_obs.sig[3].c_str(), m_obs.sig[4].c_str(), m_obs.sig[5].c_str());
    }
    return c->record_check(ok);
}

int run_bfs_mode()
{
    tlac_common::BfsStats ctx{};
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    Harness& h = get_core();
    std::array<tlac_v, 32> vs{};
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            h.ResetBehaviour();
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            if (!(h.Observe("none") == ExtractModel(vs.data()))) std::abort();
        },
        [&](const char* act_name, size_t step_idx) {
            tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));
            ObsState c_obs = RunAction(h, act_name);
            ObsState m_obs = ExtractModel(vs.data());
            if (!(c_obs == m_obs)) {
                tlac_common::mismatch(true, "valcache fuzz mismatch step %zu (%s)", step_idx, act_name ? act_name : "");
            }
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
