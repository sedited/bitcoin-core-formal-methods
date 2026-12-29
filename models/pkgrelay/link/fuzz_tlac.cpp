#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <crypto/chacha20.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <policy/packages.h>
#include <policy/truc_policy.h>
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
#include <cstring>
#include <map>
#include <functional>
#include <list>
#include <memory>
#include <mutex>
#include <optional>
#include <set>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"pkgrelay_fuzz_tlac"};
};

extern void MakeRandDeterministicDANGEROUS(const uint256& seed) noexcept;

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 200;

CTransactionRef MakeSegwitSpendTx(const CTransactionRef& parent,
                                  uint32_t out_idx,
                                  const CScript& out_spk,
                                  CAmount out_val,
                                  const CScript& witness_script)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(parent->GetHash(), out_idx);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{
        std::vector<unsigned char>{0x01},
        std::vector<unsigned char>(witness_script.begin(), witness_script.end()),
    }};
    tx.vout.emplace_back(out_val, out_spk);
    return MakeTransactionRef(tx);
}

CTransactionRef MakeSignedTx(const std::vector<std::pair<CTransactionRef, uint32_t>>& inputs,
                             const CScript& out_spk,
                             const std::vector<CAmount>& out_vals,
                             int32_t version,
                             const CKey& key,
                             size_t pad_bytes = 0)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = 0;
    tx.vin.resize(inputs.size());
    for (size_t i = 0; i < inputs.size(); ++i) {
        tx.vin[i].prevout = COutPoint(inputs[i].first->GetHash(), inputs[i].second);
        tx.vin[i].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    }
    for (CAmount v : out_vals) {
        tx.vout.emplace_back(v, out_spk);
    }
    if (pad_bytes > 0) {
        std::vector<unsigned char> pad(pad_bytes, 0x42);
        tx.vout.emplace_back(0, CScript() << OP_RETURN << pad);
    }
    for (size_t i = 0; i < inputs.size(); ++i) {
        const auto& parent = inputs[i].first;
        uint32_t out_idx = inputs[i].second;
        uint256 sighash = SignatureHash(parent->vout[out_idx].scriptPubKey, tx, i, SIGHASH_ALL,
                                        parent->vout[out_idx].nValue, SigVersion::BASE);
        std::vector<unsigned char> sig;
        if (!key.Sign(sighash, sig)) std::abort();
        sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        tx.vin[i].scriptSig = CScript() << sig;
    }
    return MakeTransactionRef(tx);
}

CTransactionRef MakeFakeOrphanTx(unsigned char tag, const CScript& out_spk, CAmount out_val,
                                 const CTransactionRef& known_parent = nullptr,
                                 uint32_t out_idx = 0, int32_t version = 2, const CKey* key = nullptr)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = 0;
    uint256 missing_prev;
    missing_prev.begin()[0] = tag;
    missing_prev.begin()[1] = 0x77;
    if (known_parent) {
        tx.vin.resize(2);
        tx.vin[0].prevout = COutPoint(known_parent->GetHash(), out_idx);
        tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        tx.vin[1].prevout = COutPoint(Txid::FromUint256(missing_prev), 0);
        tx.vin[1].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        tx.vout.emplace_back(out_val, out_spk);
        uint256 sighash = SignatureHash(known_parent->vout[out_idx].scriptPubKey, tx, 0, SIGHASH_ALL,
                                        known_parent->vout[out_idx].nValue, SigVersion::BASE);
        std::vector<unsigned char> sig;
        if (!key->Sign(sighash, sig)) std::abort();
        sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        tx.vin[0].scriptSig = CScript() << sig;
    } else {
        tx.vin.resize(1);
        tx.vin[0].prevout = COutPoint(Txid::FromUint256(missing_prev), 0);
        tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        tx.vout.emplace_back(out_val, out_spk);
    }
    return MakeTransactionRef(tx);
}

CTransactionRef MakePaddedFakeTx(unsigned char tag, const CScript& out_spk, size_t pad_bytes)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    uint256 missing_prev;
    missing_prev.begin()[0] = tag;
    missing_prev.begin()[1] = 0x88;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(Txid::FromUint256(missing_prev), 0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(1000, out_spk);
    size_t rem = pad_bytes;
    while (rem > 0) {
        size_t n = std::min<size_t>(rem, 500);
        std::vector<unsigned char> p(n, 0x42);
        tx.vout.emplace_back(0, CScript() << OP_RETURN << p);
        rem -= n;
    }
    return MakeTransactionRef(tx);
}

uint256 SeedNum(uint32_t n)
{
    uint256 u;
    std::memcpy(u.begin(), &n, sizeof(n));
    return u;
}

constexpr int SEED_CHUNKS = 20;

uint256 SeedFor(const std::vector<std::pair<int64_t, int64_t>>& picks)
{
    static std::map<std::vector<std::pair<int64_t, int64_t>>, uint256> cache;
    if (picks.empty()) return SeedNum(0);
    if (auto it = cache.find(picks); it != cache.end()) return it->second;
    for (uint32_t n = 1; n < 100000000; ++n) {
        uint256 seed = SeedNum(n);
        ChaCha20 prng{MakeByteSpan(seed)};
        bool ok = true;
        for (int c = 0; c < SEED_CHUNKS && ok; ++c) {
            uint256 key;
            prng.Keystream(MakeWritableByteSpan(key));
            FastRandomContext probe{key};
            for (const auto& [range, want] : picks) {
                if (static_cast<int64_t>(probe.randrange(static_cast<uint64_t>(range))) != want) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) return cache[picks] = seed;
    }
    std::abort();
}

std::string PackageReason(const std::string& reason)
{
    if (reason == "package-too-many-transactions") return "pkg_too_many";
    if (reason == "package-too-large") return "pkg_too_large";
    if (reason == "package-contains-duplicates") return "pkg_dups";
    if (reason == "package-not-sorted") return "pkg_not_sorted";
    if (reason == "conflict-in-package") return "pkg_conflict";
    if (reason == "TRUC-violation") return "truc_reject";
    return "rej:" + reason;
}

std::string PackageResult(const PackageMempoolAcceptResult& pres)
{
    if (pres.m_state.IsValid()) return "pkg_ok";
    if (pres.m_state.GetResult() == PackageValidationResult::PCKG_TX) {
        for (const auto& [_, r] : pres.m_tx_results) {
            if (r.m_result_type == MempoolAcceptResult::ResultType::INVALID && r.m_state.GetRejectReason() == "TRUC-violation") {
                return "truc_reject";
            }
        }
    }
    return PackageReason(pres.m_state.GetRejectReason());
}

std::string TxResult(const MempoolAcceptResult& res)
{
    if (res.m_result_type == MempoolAcceptResult::ResultType::VALID) {
        return res.m_replaced_transactions.empty() ? "mp_ok" : "sib_evict";
    }
    if (res.m_state.GetResult() == TxValidationResult::TX_MEMPOOL_POLICY && res.m_state.GetRejectReason() == "TRUC-violation") {
        return "truc_reject";
    }
    return "rej:" + res.m_state.GetRejectReason();
}

struct Observed {
    std::string tip;
    std::set<std::string> conn;
    std::set<std::string> mp;
    std::set<std::pair<std::string, std::string>> orph;
    std::optional<bool> rej_tc2;
    std::optional<bool> rej_orph;
    std::optional<bool> recons;
    bool conf_filt{false};
    bool pf_have{false};
    std::string last_res;
    std::set<std::string> more;
    std::set<std::pair<std::string, std::string>> ws;
    std::set<std::string> gd;
    std::string pkg;
    int64_t erased{0};
};

struct Harness : TestChain100Setup {
    CScript spk;
    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint32_t block_tag{1};

    CTransactionRef fund_tx;
    CTransactionRef tx_gp, tx_p, tx_c, tx_conf, tx_conf_alt;
    CTransactionRef tx_tp, tx_tc1, tx_tc1c, tx_tc2, tx_killer, tx_orph;
    CTransactionRef tx_p3, tx_c3, tx_c3sib, tx_c3big, tx_gc3, tx_c2onv3, tx_adv1, tx_adv2;
    CTransactionRef tx_pa, tx_pb, tx_cab, tx_pb_dep, tx_cab_dep, tx_pa_conf, tx_ov1, tx_ov2;
    CTransactionRef tx_pf, tx_cf;
    std::vector<std::pair<std::string, CTransactionRef>> named_txs;
    std::vector<std::pair<std::string, CTransactionRef>> mp_txs;
    std::vector<std::pair<std::string, CTransactionRef>> orph_txs;

    CBlock blkGP, blkB1_pkg, blkB2_pkg;
    CBlock blkA_truc, blkB1_truc, blkB2_truc, blkB3_truc, blkF;
    uint256 blkGP_hash, blkB1_pkg_hash, blkB2_pkg_hash;
    uint256 blkA_truc_hash, blkB1_truc_hash, blkB2_truc_hash, blkB3_truc_hash, blkF_hash;

    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* p1{nullptr};
    CNode* p2{nullptr};
    CNode* p_obs{nullptr};
    bool p1_finalized{false};
    bool p2_finalized{false};
    bool p_obs_finalized{false};
    NodeId next_id{0};
    NodeSeconds now{};

    std::mutex log_mtx;
    std::vector<std::string> step_logs;
    std::vector<std::pair<std::string, std::vector<unsigned char>>> captured_out;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    std::string last_res{"none"};
    std::set<std::string> step_more;
    std::set<std::string> step_gd;

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = true, .setup_validation_interface = true}}
    {
        LogInstance().EnableCategory(BCLog::TXPACKAGES);
        LogInstance().EnableCategory(BCLog::MEMPOOL);
        LogInstance().EnableCategory(BCLog::MEMPOOLREJ);
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;

        spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CScript ws = CScript() << OP_DROP << OP_TRUE;
        CScript wspk = GetScriptForDestination(WitnessV0ScriptHash(ws));
        CTransactionRef cb0 = m_coinbase_txns[0];
        {
            CMutableTransaction fm;
            fm.version = 2;
            fm.nLockTime = 0;
            fm.vin.resize(1);
            fm.vin[0].prevout = COutPoint(cb0->GetHash(), 0);
            fm.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
            for (int i = 0; i < 7; ++i) {
                fm.vout.emplace_back(5 * COIN, i == 2 ? wspk : spk);
            }
            uint256 sighash = SignatureHash(cb0->vout[0].scriptPubKey, fm, 0, SIGHASH_ALL,
                                            cb0->vout[0].nValue, SigVersion::BASE);
            std::vector<unsigned char> sig;
            if (!coinbaseKey.Sign(sighash, sig)) std::abort();
            sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
            fm.vin[0].scriptSig = CScript() << sig;
            fund_tx = MakeTransactionRef(fm);
        }
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }

        tx_gp = MakeSignedTx({{fund_tx, 0}}, spk, {5 * COIN - 10000}, 2, coinbaseKey);
        tx_p = MakeSignedTx({{tx_gp, 0}}, spk, {5 * COIN - 10000}, 2, coinbaseKey);
        tx_c = MakeSignedTx({{tx_p, 0}}, spk, {5 * COIN - 110000}, 2, coinbaseKey);
        tx_conf = MakeSegwitSpendTx(fund_tx, 2, spk, 5 * COIN - 10000, ws);
        tx_conf_alt = MakeSegwitSpendTx(fund_tx, 2, spk, 5 * COIN - 20000, ws);
        if (!tx_conf->HasWitness() || tx_conf->GetWitnessHash().ToUint256() == tx_conf->GetHash().ToUint256()) std::abort();

        tx_tp = MakeSignedTx({{fund_tx, 3}}, spk, {2 * COIN, 3 * COIN - 10000}, TRUC_VERSION, coinbaseKey);
        tx_tc1 = MakeSignedTx({{tx_tp, 0}, {fund_tx, 4}}, spk, {7 * COIN - 10000}, TRUC_VERSION, coinbaseKey);
        tx_tc1c = MakeSignedTx({{tx_tc1, 0}}, spk, {7 * COIN - 20000}, TRUC_VERSION, coinbaseKey);
        tx_tc2 = MakeSignedTx({{tx_tp, 1}}, spk, {3 * COIN - 60000}, TRUC_VERSION, coinbaseKey);
        tx_killer = MakeSignedTx({{fund_tx, 4}}, spk, {5 * COIN - 100000}, 2, coinbaseKey);
        tx_orph = MakeFakeOrphanTx(0x91, spk, 2 * COIN, tx_tc2, 0, TRUC_VERSION, &coinbaseKey);

        CTransactionRef cb1 = m_coinbase_txns[1];
        CAmount half = cb1->vout[0].nValue / 2;
        tx_p3 = MakeSignedTx({{cb1, 0}}, spk, {half, cb1->vout[0].nValue - half}, TRUC_VERSION, coinbaseKey);
        tx_c3 = MakeSignedTx({{tx_p3, 0}}, spk, {half - 10000}, TRUC_VERSION, coinbaseKey);
        tx_c3sib = MakeSignedTx({{tx_p3, 1}}, spk, {(cb1->vout[0].nValue - half) - 50000}, TRUC_VERSION, coinbaseKey);
        tx_c3big = MakeSignedTx({{tx_p3, 0}}, spk, {half - 20000}, TRUC_VERSION, coinbaseKey, 1200);
        tx_gc3 = MakeSignedTx({{tx_c3, 0}}, spk, {half - 20000}, TRUC_VERSION, coinbaseKey);
        tx_c2onv3 = MakeSignedTx({{tx_p3, 0}}, spk, {half - 10000}, 2, coinbaseKey);
        tx_adv1 = MakeFakeOrphanTx(0xaa, spk, 1000);
        tx_adv2 = MakeFakeOrphanTx(0xab, spk, 1000);

        tx_pa = MakeSignedTx({{fund_tx, 1}}, spk, {2 * COIN, 3 * COIN - 10000}, 2, coinbaseKey);
        tx_pb = MakeSignedTx({{fund_tx, 5}}, spk, {5 * COIN}, 2, coinbaseKey);
        tx_cab = MakeSignedTx({{tx_pa, 0}, {tx_pb, 0}}, spk, {7 * COIN - 50000}, 2, coinbaseKey);
        tx_pb_dep = MakeSignedTx({{tx_pa, 1}}, spk, {3 * COIN - 20000}, 2, coinbaseKey);
        tx_cab_dep = MakeSignedTx({{tx_pa, 0}, {tx_pb_dep, 0}}, spk, {5 * COIN - 70000}, 2, coinbaseKey);
        tx_pa_conf = MakeSignedTx({{fund_tx, 1}}, spk, {5 * COIN - 20000}, 2, coinbaseKey);
        tx_ov1 = MakePaddedFakeTx(0xc1, spk, 51500);
        tx_ov2 = MakePaddedFakeTx(0xc2, spk, 51500);
        tx_pf = MakeSignedTx({{fund_tx, 6}}, spk, {5 * COIN}, 2, coinbaseKey);
        tx_cf = MakeSignedTx({{tx_pf, 0}}, spk, {5 * COIN - 10}, 2, coinbaseKey);

        mp_txs = {
            {"gp", tx_gp}, {"p", tx_p}, {"c", tx_c},
            {"tp", tx_tp}, {"tc1", tx_tc1}, {"tc1c", tx_tc1c}, {"tc2", tx_tc2}, {"kill", tx_killer},
            {"p3", tx_p3}, {"c3", tx_c3}, {"c3sib", tx_c3sib},
            {"pa", tx_pa}, {"pb", tx_pb}, {"cab", tx_cab}, {"pb_dep", tx_pb_dep}, {"cab_dep", tx_cab_dep},
            {"pf", tx_pf}, {"cf", tx_cf},
        };
        orph_txs = {
            {"p", tx_p}, {"c", tx_c}, {"orph", tx_orph},
            {"c3", tx_c3}, {"adv1", tx_adv1}, {"adv2", tx_adv2}, {"cf", tx_cf},
        };
        named_txs = {
            {"gp", tx_gp}, {"p", tx_p}, {"c", tx_c}, {"conf", tx_conf}, {"conf_alt", tx_conf_alt},
            {"tp", tx_tp}, {"tc1", tx_tc1}, {"tc1c", tx_tc1c}, {"tc2", tx_tc2}, {"kill", tx_killer}, {"orph", tx_orph},
            {"p3", tx_p3}, {"c3", tx_c3}, {"c3sib", tx_c3sib}, {"c3big", tx_c3big}, {"gc3", tx_gc3}, {"c2onv3", tx_c2onv3},
            {"adv1", tx_adv1}, {"adv2", tx_adv2},
            {"pa", tx_pa}, {"pb", tx_pb}, {"cab", tx_cab}, {"pb_dep", tx_pb_dep}, {"cab_dep", tx_cab_dep}, {"pa_conf", tx_pa_conf},
            {"pf", tx_pf}, {"cf", tx_cf},
        };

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
        step_more.clear();
        step_gd.clear();
    }

    std::string NameOfHash(const std::string& h) const
    {
        for (const auto& [name, tx] : named_txs) {
            if (tx->GetHash().ToString() == h || tx->GetWitnessHash().ToString() == h) return name;
        }
        return "?" + h;
    }

    std::string PeerName(NodeId id) const
    {
        if (p1 && id == p1->GetId()) return "p1";
        if (p2 && id == p2->GetId()) return "p2";
        return "?" + std::to_string(id);
    }

    void ReadStepLogs(Observed& o)
    {
        std::vector<std::string> logs;
        {
            std::lock_guard<std::mutex> lk(log_mtx);
            logs = step_logs;
        }
        o.pkg = "none";
        o.erased = 0;
        const std::string added{"added "};
        const std::string to_peer{" to peer "};
        const std::string eval{"package evaluation for "};
        const std::string erased{"Erased "};
        const std::string erased_tail{" orphan transaction(s) included or conflicted by block"};
        for (const auto& s : logs) {
            size_t a = s.find(added);
            size_t t = s.find(to_peer);
            if (a != std::string::npos && t != std::string::npos && s.find(" workset") != std::string::npos) {
                std::string txid = s.substr(a + added.size(), 64);
                NodeId id = std::stoll(s.substr(t + to_peer.size()));
                o.ws.emplace(NameOfHash(txid), PeerName(id));
            }
            if (s.find(eval) != std::string::npos) {
                if (s.find("package accepted") != std::string::npos) {
                    o.pkg = o.pkg == "none" ? "ok" : "multi";
                } else if (s.find("package rejected") != std::string::npos) {
                    o.pkg = o.pkg == "none" ? "rej" : "multi";
                }
            }
            size_t e = s.find(erased);
            if (e != std::string::npos && s.find(erased_tail) != std::string::npos) {
                o.erased += std::stoll(s.substr(e + erased.size()));
            }
        }
    }

    std::set<std::string> GetDataNames()
    {
        std::set<std::string> names;
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& [mtype, data] : captured_out) {
            if (mtype != NetMsgType::GETDATA) continue;
            std::vector<CInv> vInv;
            SpanReader ds{data};
            ds >> vInv;
            for (const CInv& inv : vInv) names.insert(NameOfHash(inv.hash.ToString()));
        }
        return names;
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
        bool has_wit = false;
        for (const auto& tx : txns) {
            block.vtx.push_back(tx);
            if (tx->HasWitness()) has_wit = true;
        }
        if (has_wit) {
            LOCK(cs_main);
            m_node.chainman->GenerateCoinbaseCommitment(block, base_tip);
        }
        block.hashMerkleRoot = BlockMerkleRoot(block);
        while (!CheckProofOfWork(block.GetHash(), block.nBits, consensus)) ++block.nNonce;
        return block;
    }

    void BuildCandidateBlocks()
    {
        uint32_t base_time = 0, nbits = 0;
        {
            LOCK(cs_main);
            base_time = std::max<uint32_t>(base_tip->GetMedianTimePast(), base_tip->GetBlockTime());
            nbits = base_tip->nBits;
        }
        blkGP = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_gp, tx_conf});
        blkB1_pkg = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_conf_alt});
        blkB2_pkg = BuildBlock(blkB1_pkg.GetHash(), base_tip->nHeight + 2, blkB1_pkg.nTime, nbits, {});

        blkA_truc = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_tp});
        blkB1_truc = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {});
        blkB2_truc = BuildBlock(blkB1_truc.GetHash(), base_tip->nHeight + 2, blkB1_truc.nTime, nbits, {});
        blkB3_truc = BuildBlock(blkB2_truc.GetHash(), base_tip->nHeight + 3, blkB2_truc.nTime, nbits, {});
        blkF = BuildBlock(base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_pf, tx_cf});

        blkGP_hash = blkGP.GetHash();
        blkB1_pkg_hash = blkB1_pkg.GetHash();
        blkB2_pkg_hash = blkB2_pkg.GetHash();
        blkA_truc_hash = blkA_truc.GetHash();
        blkB1_truc_hash = blkB1_truc.GetHash();
        blkB2_truc_hash = blkB2_truc.GetHash();
        blkB3_truc_hash = blkB3_truc.GetHash();
        blkF_hash = blkF.GetHash();
    }

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& tx : {tx_gp, tx_p, tx_c, tx_conf, tx_conf_alt,
                               tx_tp, tx_tc1, tx_tc1c, tx_tc2, tx_killer, tx_orph,
                               tx_gc3, tx_c3sib, tx_c3, tx_c3big, tx_c2onv3, tx_p3,
                               tx_cab, tx_cab_dep, tx_pb_dep, tx_pb, tx_pa, tx_pa_conf, tx_cf, tx_pf}) {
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
        if (p1 && peerman && !p1_finalized) peerman->FinalizeNode(*p1);
        if (p2 && peerman && !p2_finalized) peerman->FinalizeNode(*p2);
        if (p_obs && peerman && !p_obs_finalized) peerman->FinalizeNode(*p_obs);
        p1 = p2 = p_obs = nullptr;
        p1_finalized = p2_finalized = p_obs_finalized = false;
        if (connman) connman->ClearTestNodes();
        peerman.reset();
        connman.reset();
    }

    CNode* MakePeer(bool do_verack)
    {
        CNode* node = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "",
                                ConnectionType::OUTBOUND_FULL_RELAY, false, 0};
        peerman->InitializeNode(*node, SERVICES);
        connman->AddTestNode(*node);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*node);
        }
        DeliverMsgOnce(*node, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION,
            Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
            int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
            uint64_t{0}, std::string{"/test/"}, int32_t{0}, true));
        DeliverMsgOnce(*node, NetMsg::Make(NetMsgType::WTXIDRELAY));
        if (do_verack) {
            DeliverMsgOnce(*node, NetMsg::Make(NetMsgType::VERACK));
        } else {
            node->fSuccessfullyConnected = true;
        }
        return node;
    }

    bool StepPeer(CNode& node)
    {
        bool more = false;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            node.fPauseSend = false;
            more = connman->ProcessMessagesOnce(node);
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (more && &node == p1) step_more.insert("p1");
        if (more && &node == p2) step_more.insert("p2");
        return more;
    }

    void DeliverMsgOnce(CNode& node, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(node);
        (void)connman->ReceiveMsgFrom(node, std::move(m));
        StepPeer(node);
    }

    bool ProbeAlreadyHave(const CTransactionRef& tx)
    {
        ClearLogs();
        std::vector<CInv> vInv;
        vInv.emplace_back(MSG_WTX, tx->GetWitnessHash().ToUint256());
        DeliverMsgOnce(*p_obs, NetMsg::Make(NetMsgType::INV, vInv));
        std::string needle = "got inv: wtx " + tx->GetWitnessHash().ToString() + " have peer=" + std::to_string(p_obs->GetId());
        return LogHas(needle);
    }

    std::set<std::string> OrphanPeers(const CTransactionRef& tx) const
    {
        std::set<std::string> res;
        for (const auto& info : peerman->GetOrphanTransactions()) {
            if (info.tx->GetWitnessHash() == tx->GetWitnessHash()) {
                if (p1 && !p1_finalized && info.announcers.contains(p1->GetId())) res.insert("p1");
                if (p2 && !p2_finalized && info.announcers.contains(p2->GetId())) res.insert("p2");
            }
        }
        return res;
    }

    uint256 ActiveTipHash() const
    {
        LOCK(cs_main);
        return m_node.chainman->ActiveChain().Tip()->GetBlockHash();
    }

    void Reset()
    {
        TeardownNet();
        BlockValidationState state;
        MakeRandDeterministicDANGEROUS(SeedNum(0));
        for (const uint256& h : {blkGP_hash, blkB1_pkg_hash, blkA_truc_hash, blkB1_truc_hash, blkF_hash}) {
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
        opts.deterministic_rng = false;
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        m_node.validation_signals->RegisterValidationInterface(peerman.get());

        p1 = MakePeer(true);
        p2 = MakePeer(true);
        p_obs = MakePeer(false);
        p1_finalized = p2_finalized = p_obs_finalized = false;

        ClearLogs();
        last_res = "none";
    }

    void CmdP1SendGP()
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_gp)));
        last_res = m_node.mempool->exists(tx_gp->GetHash()) ? "mp_ok" : "none";
    }

    void CmdSendP(CNode& peer)
    {
        ClearLogs();
        DeliverMsgOnce(peer, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_p)));
        bool in_mp = m_node.mempool->exists(tx_p->GetHash());
        bool c_in_mp = m_node.mempool->exists(tx_c->GetHash());
        if (in_mp && c_in_mp) {
            last_res = "pkg_ok";
        } else if (!OrphanPeers(tx_p).empty()) {
            last_res = "orph_added";
        } else {
            last_res = "recons_cached";
        }
    }

    void CmdP1SendC()
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_c)));
        last_res = !OrphanPeers(tx_c).empty() ? "orph_added" : "none";
    }

    void CmdPollGetDataP1()
    {
        ClearLogs();
        now += std::chrono::seconds{5};
        SetMockTime(now);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*p1);
        }
        connman->FlushSendBuffer(*p1);
        step_gd = GetDataNames();
        last_res = step_gd.contains("p") ? "getdata_sent" : "getdata_none";
    }

    void CmdPoll(CNode& peer)
    {
        ClearLogs();
        now += std::chrono::seconds{5};
        SetMockTime(now);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(peer);
        }
        connman->FlushSendBuffer(peer);
        step_gd = GetDataNames();
        last_res = "poll";
    }

    void CmdInv(CNode& peer, const CTransactionRef& tx, const char* res)
    {
        ClearLogs();
        std::vector<CInv> vInv;
        vInv.emplace_back(MSG_WTX, tx->GetWitnessHash().ToUint256());
        DeliverMsgOnce(peer, NetMsg::Make(NetMsgType::INV, vInv));
        last_res = res;
    }

    void CmdSendTx(CNode& peer, const CTransactionRef& tx, const char* res)
    {
        ClearLogs();
        DeliverMsgOnce(peer, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        last_res = res;
    }

    void CmdP2Inv(const CTransactionRef& tx)
    {
        ClearLogs();
        std::vector<CInv> vInv;
        vInv.emplace_back(MSG_WTX, tx->GetWitnessHash().ToUint256());
        DeliverMsgOnce(*p2, NetMsg::Make(NetMsgType::INV, vInv));
        last_res = OrphanPeers(tx).contains("p2") ? "ann_added" : "ann_dropped";
    }

    void CmdDisconnectP1()
    {
        ClearLogs();
        p1->fDisconnect = true;
        peerman->FinalizeNode(*p1);
        p1_finalized = true;
        last_res = "disc_ok";
    }

    bool StepLivePeers()
    {
        bool processed = false;
        if (p1 && !p1_finalized) processed |= StepPeer(*p1);
        if (p2 && !p2_finalized) processed |= StepPeer(*p2);
        return processed;
    }

    void CmdReconsiderOrphan()
    {
        ClearLogs();
        StepLivePeers();
        bool p_mp = m_node.mempool->exists(tx_p->GetHash());
        bool c_mp = m_node.mempool->exists(tx_c->GetHash());
        if (p_mp && c_mp) {
            last_res = "recons_1p1c_ok";
        } else if (!OrphanPeers(tx_p).empty()) {
            last_res = "recons_missing_parent";
        } else {
            last_res = "recons_dropped";
        }
    }

    void CmdConnectBlocks(const std::vector<const CBlock*>& blks, const char* res_name)
    {
        ClearLogs();
        for (const CBlock* b : blks) {
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(*b), true, true, nullptr)) std::abort();
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        last_res = res_name;
    }

    void CmdSubmitTxP1(const CTransactionRef& tx, const char* ok_res)
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        last_res = m_node.mempool->exists(tx->GetHash()) ? ok_res : "none";
    }

    void CmdP1SendTC2()
    {
        bool had_tc1 = m_node.mempool->exists(tx_tc1->GetHash());
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_tc2)));
        bool tc2_mp = m_node.mempool->exists(tx_tc2->GetHash());
        bool tc1_mp = m_node.mempool->exists(tx_tc1->GetHash());
        if (tc2_mp) {
            last_res = (had_tc1 && !tc1_mp) ? "truc_evict" : "mp_ok";
        } else {
            last_res = "truc_rej";
        }
    }

    void CmdRpcAcceptTC2()
    {
        ClearLogs();
        {
            LOCK(cs_main);
            (void)m_node.chainman->ProcessTransaction(tx_tc2);
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        last_res = m_node.mempool->exists(tx_tc2->GetHash()) ? "rpc_ok" : "none";
    }

    void CmdP1SendOrph()
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_orph)));
        if (!OrphanPeers(tx_orph).empty()) {
            last_res = "orph_added";
        } else if (LogHas("not keeping orphan with rejected parents")) {
            last_res = "rej_parents";
        } else {
            last_res = "none";
        }
    }

    void CmdSubmitChildOrphan()
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_c3)));
        last_res = !OrphanPeers(tx_c3).empty() ? "orphan" : "unexpected";
    }

    void CmdSubmitParentSoloOr1p1c()
    {
        ClearLogs();
        DeliverMsgOnce(*p1, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_p3)));
        if (m_node.mempool->exists(tx_p3->GetHash()) && m_node.mempool->exists(tx_c3->GetHash())) {
            last_res = "pkg_ok";
        } else {
            last_res = "solo_fail";
        }
    }

    void CmdSubmitTrucSibling()
    {
        ClearLogs();
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx_c3sib, GetTime(), false, false);
        last_res = TxResult(res);
    }

    void CmdSubmitDirectPkg(const Package& pkg)
    {
        ClearLogs();
        LOCK(cs_main);
        auto pres = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, pkg, false, std::nullopt);
        last_res = PackageResult(pres);
    }

    void CmdSubmitRpcPkg(const Package& pkg)
    {
        ClearLogs();
        if (pkg.size() > 1 && !IsChildWithParentsTree(pkg)) {
            last_res = IsChildWithParents(pkg) ? "topo_not_tree" : "topo_not_cwp";
            return;
        }
        LOCK(cs_main);
        auto pres = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, pkg, false, std::nullopt);
        last_res = PackageResult(pres);
    }

    void CmdSubmitTrucGrandchild()
    {
        ClearLogs();
        LOCK(cs_main);
        auto res = AcceptToMemoryPool(m_node.chainman->ActiveChainstate(), tx_gc3, GetTime(), false, false);
        last_res = res.m_result_type == MempoolAcceptResult::ResultType::VALID ? "pkg_ok" : TxResult(res);
    }

    void CmdSubmitOver25Pkg()
    {
        Package pkg;
        pkg.reserve(MAX_PACKAGE_COUNT + 1);
        for (uint32_t i = 0; i < MAX_PACKAGE_COUNT + 1; ++i) {
            pkg.push_back(MakeFakeOrphanTx(static_cast<unsigned char>(1 + i), spk, 1000));
        }
        CmdSubmitDirectPkg(pkg);
    }

    void CmdAdvAddOrphan()
    {
        ClearLogs();
        const auto& tx = !OrphanPeers(tx_adv1).contains("p2") ? tx_adv1 : tx_adv2;
        DeliverMsgOnce(*p2, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        last_res = "adv_orphan";
    }

    void CmdAdvDisconnect()
    {
        ClearLogs();
        p2->fDisconnect = true;
        peerman->FinalizeNode(*p2);
        p2_finalized = true;
        last_res = "disc";
    }

    Observed Observe()
    {
        Observed o;
        ReadStepLogs(o);
        o.more = step_more;
        o.gd = step_gd;
        uint256 tip_h = ActiveTipHash();
        o.tip = "base";
        if (tip_h == blkGP_hash || tip_h == blkA_truc_hash) o.tip = "blkA";
        else if (tip_h == blkB2_pkg_hash || tip_h == blkB2_truc_hash) o.tip = "blkB2";
        else if (tip_h == blkB3_truc_hash) o.tip = "blkB3";
        else if (tip_h == blkF_hash) o.tip = "blkF";

        if (p1 && !p1_finalized && !p1->fDisconnect.load()) o.conn.insert("p1");
        if (p2 && !p2_finalized && !p2->fDisconnect.load()) o.conn.insert("p2");

        for (const auto& [name, tx] : mp_txs) {
            if (m_node.mempool->exists(tx->GetHash())) o.mp.insert(name);
        }
        for (const auto& [name, tx] : orph_txs) {
            for (const auto& peer : OrphanPeers(tx)) {
                o.orph.emplace(name, peer);
            }
        }

        bool p_in_orph = o.orph.contains({"p", "p1"}) || o.orph.contains({"p", "p2"});
        if (!o.mp.contains("p") && !p_in_orph) o.recons = ProbeAlreadyHave(tx_p);

        o.conf_filt = ProbeAlreadyHave(tx_conf);

        if (!o.mp.contains("tc2")) o.rej_tc2 = ProbeAlreadyHave(tx_tc2);
        bool orph_in_orph = o.orph.contains({"orph", "p1"}) || o.orph.contains({"orph", "p2"});
        if (!orph_in_orph) o.rej_orph = ProbeAlreadyHave(tx_orph);
        o.pf_have = ProbeAlreadyHave(tx_pf);

        o.last_res = last_res;
        return o;
    }

    bool ApplyAction(const char* act, const uint256& seed)
    {
        ClearLogs();
        MakeRandDeterministicDANGEROUS(seed);
        return Dispatch(act);
    }

    bool Dispatch(const char* act)
    {
        if (std::strcmp(act, "P1SendGP") == 0) { CmdP1SendGP(); return true; }
        if (std::strcmp(act, "P1SendP") == 0) { CmdSendP(*p1); return true; }
        if (std::strcmp(act, "P2SendP") == 0) { CmdSendP(*p2); return true; }
        if (std::strcmp(act, "P1SendC") == 0) { CmdP1SendC(); return true; }
        if (std::strcmp(act, "PollGetDataP1") == 0) { CmdPollGetDataP1(); return true; }
        if (std::strcmp(act, "P2InvP") == 0) { CmdP2Inv(tx_p); return true; }
        if (std::strcmp(act, "P2InvC") == 0) { CmdP2Inv(tx_c); return true; }
        if (std::strcmp(act, "DisconnectP1") == 0) { CmdDisconnectP1(); return true; }
        if (std::strcmp(act, "ReconsiderOrphan") == 0) { CmdReconsiderOrphan(); return true; }
        if (std::strcmp(act, "ConnectBlkGP") == 0) { CmdConnectBlocks({&blkGP}, "blk_ok"); return true; }
        if (std::strcmp(act, "ReorgForkB") == 0) { CmdConnectBlocks({&blkB1_pkg, &blkB2_pkg}, "reorg_ok"); return true; }
        if (std::strcmp(act, "SubmitTP") == 0) { CmdSubmitTxP1(tx_tp, "mp_ok"); return true; }
        if (std::strcmp(act, "SubmitTC1") == 0) { CmdSubmitTxP1(tx_tc1, "mp_ok"); return true; }
        if (std::strcmp(act, "SubmitTC1C") == 0) { CmdSubmitTxP1(tx_tc1c, "mp_ok"); return true; }
        if (std::strcmp(act, "ConnectBlkA") == 0) { CmdConnectBlocks({&blkA_truc}, "blk_ok"); return true; }
        if (std::strcmp(act, "ReorgToB2") == 0) { CmdConnectBlocks({&blkB1_truc, &blkB2_truc}, "reorg_ok"); return true; }
        if (std::strcmp(act, "P1SendTC2") == 0) { CmdP1SendTC2(); return true; }
        if (std::strcmp(act, "P1SendKiller") == 0) { CmdSubmitTxP1(tx_killer, "rbf_ok"); return true; }
        if (std::strcmp(act, "RpcAcceptTC2") == 0) { CmdRpcAcceptTC2(); return true; }
        if (std::strcmp(act, "P1SendOrph") == 0) { CmdP1SendOrph(); return true; }
        if (std::strcmp(act, "ConnectBlkB3") == 0) { CmdConnectBlocks({&blkB3_truc}, "blk_ok"); return true; }
        if (std::strcmp(act, "SubmitChildOrphan") == 0) { CmdSubmitChildOrphan(); return true; }
        if (std::strcmp(act, "SubmitParentSoloOr1p1c") == 0) { CmdSubmitParentSoloOr1p1c(); return true; }
        if (std::strcmp(act, "SubmitTrucSibling") == 0) { CmdSubmitTrucSibling(); return true; }
        if (std::strcmp(act, "SubmitTrucBigChildPkg") == 0) { CmdSubmitDirectPkg({tx_p3, tx_c3big}); return true; }
        if (std::strcmp(act, "SubmitTrucGrandchild") == 0) { CmdSubmitTrucGrandchild(); return true; }
        if (std::strcmp(act, "SubmitV2ChildOnV3Pkg") == 0) { CmdSubmitDirectPkg({tx_p3, tx_c2onv3}); return true; }
        if (std::strcmp(act, "SubmitOver25Pkg") == 0) { CmdSubmitOver25Pkg(); return true; }
        if (std::strcmp(act, "AdvAddOrphan") == 0) { CmdAdvAddOrphan(); return true; }
        if (std::strcmp(act, "AdvDisconnect") == 0) { CmdAdvDisconnect(); return true; }
        if (std::strcmp(act, "SubmitTopoSinglePkg") == 0) { CmdSubmitRpcPkg({tx_pa}); return true; }
        if (std::strcmp(act, "SubmitTopoTreePkg") == 0) { CmdSubmitRpcPkg({tx_pa, tx_pb, tx_cab}); return true; }
        if (std::strcmp(act, "SubmitTopoNonTreePkg") == 0) { CmdSubmitRpcPkg({tx_pa, tx_pb_dep, tx_cab_dep}); return true; }
        if (std::strcmp(act, "SubmitTopoNotCwpPkg") == 0) { CmdSubmitRpcPkg({tx_pa, tx_pb}); return true; }
        if (std::strcmp(act, "SubmitTopoDupPkg") == 0) { CmdSubmitDirectPkg({tx_pa, tx_pa}); return true; }
        if (std::strcmp(act, "SubmitTopoUnsortedPkg") == 0) { CmdSubmitDirectPkg({tx_cab, tx_pa, tx_pb}); return true; }
        if (std::strcmp(act, "SubmitTopoConflictPkg") == 0) { CmdSubmitDirectPkg({tx_pa, tx_pa_conf}); return true; }
        if (std::strcmp(act, "SubmitTopoOverweightPkg") == 0) { CmdSubmitDirectPkg({tx_ov1, tx_ov2}); return true; }
        if (std::strcmp(act, "P1SendCF") == 0) { CmdSendTx(*p1, tx_cf, "cf_sent"); return true; }
        if (std::strcmp(act, "P2InvCF") == 0) { CmdInv(*p2, tx_cf, "inv_sent"); return true; }
        if (std::strcmp(act, "P2InvPF") == 0) { CmdInv(*p2, tx_pf, "inv_sent"); return true; }
        if (std::strcmp(act, "P2InvConf") == 0) { CmdInv(*p2, tx_conf, "inv_sent"); return true; }
        if (std::strcmp(act, "P1SendPF") == 0) { CmdSendTx(*p1, tx_pf, "pf_sent"); return true; }
        if (std::strcmp(act, "PollP1") == 0) { CmdPoll(*p1); return true; }
        if (std::strcmp(act, "PollP2") == 0) { CmdPoll(*p2); return true; }
        if (std::strcmp(act, "ConnectBlkF") == 0) { CmdConnectBlocks({&blkF}, "blk_ok"); return true; }
        return false;
    }
};

struct VarIdx {
    int tip, conn, mp, orph, rej, recons, confFilt, lastRes, obs, fst;
};

Harness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 250;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};

std::set<std::pair<std::string, std::string>> read_pair_set(tlac_v s)
{
    std::set<std::pair<std::string, std::string>> out;
    size_t n = tlac_v_len(s);
    for (size_t i = 0; i < n; ++i) {
        tlac_v e = tlac_v_set_elem(s, i);
        out.emplace(tlac_common::fcn_str_at(e, 1), tlac_common::fcn_str_at(e, 2));
    }
    return out;
}

std::vector<std::pair<int64_t, int64_t>> read_picks(tlac_v s)
{
    std::vector<std::pair<int64_t, int64_t>> out;
    size_t n = tlac_v_len(s);
    out.reserve(n);
    for (size_t i = 1; i <= n; ++i) {
        tlac_v e = tlac_common::fcn_get_int(s, static_cast<int64_t>(i));
        out.emplace_back(tlac_common::fcn_int_at(e, 1), tlac_common::fcn_int_at(e, 2));
    }
    return out;
}

uint256 cur_seed()
{
    tlac_v v_obs = tlac_common::cur_var(g_v.obs);
    return SeedFor(read_picks(tlac_common::rec_get(v_obs, "picks")));
}

std::string fmt_set(const std::set<std::string>& s)
{
    std::string r = "{";
    bool first = true;
    for (const auto& x : s) {
        if (!first) r += ",";
        first = false;
        r += x;
    }
    return r + "}";
}

std::string fmt_pairs(const std::set<std::pair<std::string, std::string>>& s)
{
    std::string r = "{";
    bool first = true;
    for (const auto& [a, b] : s) {
        if (!first) r += ",";
        first = false;
        r += a + ":" + b;
    }
    return r + "}";
}

const char* fmt_opt(const std::optional<bool>& b)
{
    return !b ? "?" : (*b ? "1" : "0");
}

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
    g_v.tip = tlac_common::var_index("tip");
    g_v.conn = tlac_common::var_index("conn");
    g_v.mp = tlac_common::var_index("mp");
    g_v.orph = tlac_common::var_index("orph");
    g_v.rej = tlac_common::var_index("rej");
    g_v.recons = tlac_common::var_index("recons");
    g_v.confFilt = tlac_common::var_index("confFilt");
    g_v.lastRes = tlac_common::var_index("lastRes");
    g_v.obs = tlac_common::var_index("obs");
    g_v.fst = tlac_common::var_index("fst");
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    auto m_conn = tlac_common::to_str_set(vs[g_v.conn]);
    auto m_mp = tlac_common::to_str_set(vs[g_v.mp]);
    auto m_orph = read_pair_set(vs[g_v.orph]);
    auto m_rej = tlac_common::to_str_set(vs[g_v.rej]);
    bool m_recons = tlac_common::as_bool(vs[g_v.recons]);
    bool m_cf = tlac_common::as_bool(vs[g_v.confFilt]);
    bool m_pf_have = tlac_common::rec_bool(vs[g_v.fst], "have");
    std::string m_res = tlac_common::as_str(vs[g_v.lastRes]);
    if (m_res == "recons_1p1c_dropped" || m_res == "recons_work_cached") m_res = "recons_dropped";
    bool m_rej_tc2 = m_rej.contains("tc2");
    bool m_rej_orph = m_rej.contains("orph");

    tlac_v v_obs = vs[g_v.obs];
    auto m_more = tlac_common::to_str_set(tlac_common::rec_get(v_obs, "more"));
    auto m_ws = read_pair_set(tlac_common::rec_get(v_obs, "ws"));
    auto m_gd = tlac_common::to_str_set(tlac_common::rec_get(v_obs, "gd"));
    std::string m_pkg = tlac_common::rec_str(v_obs, "pkg");
    int64_t m_erased = tlac_common::rec_int(v_obs, "erased");

    if (m_tip != c.tip || m_conn != c.conn || m_mp != c.mp || m_orph != c.orph ||
        (c.rej_tc2 && *c.rej_tc2 != m_rej_tc2) || (c.rej_orph && *c.rej_orph != m_rej_orph) ||
        (c.recons && *c.recons != m_recons) || m_cf != c.conf_filt || m_pf_have != c.pf_have ||
        m_res != c.last_res || m_more != c.more || m_ws != c.ws || m_gd != c.gd ||
        m_pkg != c.pkg || m_erased != c.erased) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "pkgrelay step %zu (%s): mismatch "
                                     "model=(tip=%s conn=%s mp=%s orph=%s rej_tc2=%d rej_orph=%d r=%d cf=%d pf=%d res=%s more=%s ws=%s gd=%s pkg=%s erased=%lld) "
                                     "core=(tip=%s conn=%s mp=%s orph=%s rej_tc2=%s rej_orph=%s r=%s cf=%d pf=%d res=%s more=%s ws=%s gd=%s pkg=%s erased=%lld)",
                                     step, act,
                                     m_tip.c_str(), fmt_set(m_conn).c_str(), fmt_set(m_mp).c_str(), fmt_pairs(m_orph).c_str(),
                                     (int)m_rej_tc2, (int)m_rej_orph, (int)m_recons, (int)m_cf, (int)m_pf_have, m_res.c_str(),
                                     fmt_set(m_more).c_str(), fmt_pairs(m_ws).c_str(), fmt_set(m_gd).c_str(), m_pkg.c_str(), (long long)m_erased,
                                     c.tip.c_str(), fmt_set(c.conn).c_str(), fmt_set(c.mp).c_str(), fmt_pairs(c.orph).c_str(),
                                     fmt_opt(c.rej_tc2), fmt_opt(c.rej_orph), fmt_opt(c.recons), (int)c.conf_filt, (int)c.pf_have, c.last_res.c_str(),
                                     fmt_set(c.more).c_str(), fmt_pairs(c.ws).c_str(), fmt_set(c.gd).c_str(), c.pkg.c_str(), (long long)c.erased);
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
    if (!g_core->ApplyAction(act, cur_seed())) {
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
            if (!g_core->ApplyAction(act, cur_seed())) {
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
