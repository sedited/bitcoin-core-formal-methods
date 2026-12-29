#include "../../../tools/fuzz_tlac_common.h"

#include <addresstype.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <interfaces/mining.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/miner.h>
#include <node/mining_types.h>
#include <node/protocol_version.h>
#include <policy/ephemeral_policy.h>
#include <policy/feerate.h>
#include <policy/policy.h>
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
#include <chrono>
#include <cstring>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"pinning_fuzz_tlac"};
};

extern void MakeRandDeterministicDANGEROUS(const uint256& seed) noexcept;

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 200;

uint256 SeedNum(uint32_t n)
{
    uint256 u;
    std::memcpy(u.begin(), &n, sizeof(n));
    return u;
}

CTransactionRef MakeSignedCoinbaseSpend(const CTransactionRef& cb,
                                        const std::vector<std::pair<CAmount, CScript>>& outs,
                                        const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(cb->GetHash(), 0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    for (const auto& [val, spk] : outs) {
        tx.vout.emplace_back(val, spk);
    }
    uint256 sighash = SignatureHash(cb->vout[0].scriptPubKey, tx, 0, SIGHASH_ALL,
                                    cb->vout[0].nValue, SigVersion::BASE);
    std::vector<unsigned char> sig;
    if (!key.Sign(sighash, sig)) std::abort();
    sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
    tx.vin[0].scriptSig = CScript() << sig;
    return MakeTransactionRef(tx);
}

void PadTxToExactWeight(CMutableTransaction& tx, int64_t target_weight)
{
    int64_t cur_w = GetTransactionWeight(CTransaction(tx));
    if (cur_w > target_weight) std::abort();
    if ((target_weight - cur_w) % 4 != 0) std::abort();
    int64_t rem_bytes = (target_weight - cur_w) / 4;
    while (rem_bytes > 520) {
        int64_t data_len = std::min<int64_t>(rem_bytes - 14, 500);
        std::vector<unsigned char> p(static_cast<size_t>(data_len), 0x42);
        tx.vout.emplace_back(0, CScript() << OP_RETURN << p);
        cur_w = GetTransactionWeight(CTransaction(tx));
        rem_bytes = (target_weight - cur_w) / 4;
    }
    if (rem_bytes > 0) {
        for (int64_t d = 0; d <= rem_bytes; ++d) {
            CMutableTransaction probe = tx;
            CScript s;
            s << OP_RETURN;
            if (d > 0) s << std::vector<unsigned char>(static_cast<size_t>(d), 0x43);
            probe.vout.emplace_back(0, s);
            if (GetTransactionWeight(CTransaction(probe)) == target_weight) {
                tx = std::move(probe);
                return;
            }
        }
        std::abort();
    }
}

CTransactionRef MakeP2WSHTx(const std::vector<std::tuple<CTransactionRef, uint32_t, std::vector<unsigned char>>>& inputs,
                            const std::vector<std::pair<CAmount, CScript>>& outs,
                            int32_t version,
                            int64_t target_vsize)
{
    CMutableTransaction tx;
    tx.version = version;
    tx.nLockTime = 0;
    tx.vin.resize(inputs.size());
    for (size_t i = 0; i < inputs.size(); ++i) {
        const auto& [par, idx, wscript] = inputs[i];
        tx.vin[i].prevout = COutPoint(par->GetHash(), idx);
        tx.vin[i].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
        tx.vin[i].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{wscript}};
    }
    for (const auto& [val, spk] : outs) {
        tx.vout.emplace_back(val, spk);
    }
    PadTxToExactWeight(tx, target_vsize * WITNESS_SCALE_FACTOR);
    CTransactionRef ref = MakeTransactionRef(tx);
    if (GetTransactionWeight(*ref) != target_vsize * WITNESS_SCALE_FACTOR) std::abort();
    return ref;
}

CTransactionRef MakeMalleatedCopy(const CTransactionRef& orig, const std::vector<unsigned char>& wscript)
{
    CMutableTransaction tx{*orig};
    if (tx.vin.empty()) std::abort();
    tx.vin[0].scriptWitness = CScriptWitness{std::vector<std::vector<unsigned char>>{std::vector<unsigned char>{0x00}, wscript}};
    CTransactionRef ref = MakeTransactionRef(tx);
    if (ref->GetHash() != orig->GetHash()) std::abort();
    if (ref->GetWitnessHash() == orig->GetWitnessHash()) std::abort();
    return ref;
}

CTransactionRef MakeFloodOrphan(unsigned char tag, const CScript& out_spk, int64_t target_weight)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.nLockTime = 0;
    uint256 missing;
    missing.begin()[0] = tag;
    missing.begin()[1] = 0x99;
    tx.vin.resize(1);
    tx.vin[0].prevout = COutPoint(Txid::FromUint256(missing), 0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(1000, out_spk);
    PadTxToExactWeight(tx, target_weight);
    CTransactionRef ref = MakeTransactionRef(tx);
    if (GetTransactionWeight(*ref) != target_weight) std::abort();
    return ref;
}

struct Observed {
    std::string tip;
    std::set<std::string> mp;
    std::set<std::string> c_orph;
    std::set<std::string> adv_orph;
    std::set<std::string> tmpl;
    std::set<std::string> req_sent;
    bool rej_pmal{false};
    bool rej_je_bad{false};
    std::optional<bool> have_p;
    std::optional<bool> have_c;
    std::optional<bool> have_jdiag;
    bool conf_filt{false};
};

struct Harness : TestChain100Setup {
    CScript cb_spk;
    std::vector<unsigned char> wscript4;
    std::vector<unsigned char> wscript2;
    CScript p2wsh4_spk;
    CScript p2wsh2_spk;

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;
    uint32_t block_tag{1};

    CTransactionRef fund_tx;
    CTransactionRef tx_p_v3, tx_pmal_v3, tx_j_v3, tx_jdiag_v3, tx_c_v3, tx_j2_v3;
    CTransactionRef tx_p_v2, tx_pmal_v2, tx_j_v2, tx_c_v2;
    CTransactionRef tx_pe, tx_je_bad, tx_ce;
    CTransactionRef tx_f1, tx_f2;
    CTransactionRef tx_o1, tx_o2, tx_o3;

    CTransactionRef tx_p, tx_pmal, tx_j, tx_jdiag, tx_c, tx_j2;
    bool is_v2{false};
    bool is_trim{false};
    bool is_reorg{false};
    size_t trim_limit{0};

    CBlock blkA, blkB1, blkB2, blkB3;
    uint256 blkA_hash, blkB1_hash, blkB2_hash, blkB3_hash;

    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::unique_ptr<interfaces::Mining> mining;
    node::BlockCreateOptions block_opts;
    std::unique_ptr<interfaces::BlockTemplate> cur_tmpl;
    std::set<std::string> tmpl_set;

    CNode* pH{nullptr};
    CNode* pA{nullptr};
    CNode* pPkg{nullptr};
    CNode* pObs{nullptr};
    bool pH_fin{false}, pA_fin{false}, pPkg_fin{false}, pObs_fin{false};
    NodeId next_id{0};
    NodeSeconds now{};
    NodeSeconds ready_time{};
    std::set<std::string> a_inflight;
    std::set<std::string> last_req;
    bool req_ticked{false};

    std::mutex log_mtx;
    bool capture_logs{false};
    std::vector<std::string> step_logs;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    Harness() : TestChain100Setup{
        ChainType::REGTEST,
        TestOpts{
            .extra_args = {
                "-minrelaytxfee=0.00001000",
                "-incrementalrelayfee=0.00001000",
                "-blockmintxfee=0.00001000",
                "-nodebuglogfile",
            },
            .setup_net = true,
            .setup_validation_interface = true}}
    {
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            if (!capture_logs) return;
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;

        cb_spk = GetScriptForRawPubKey(coinbaseKey.GetPubKey());
        CScript ws4 = CScript() << OP_NOP << OP_NOP << OP_NOP << OP_1;
        CScript ws2 = CScript() << OP_NOP << OP_1;
        wscript4.assign(ws4.begin(), ws4.end());
        wscript2.assign(ws2.begin(), ws2.end());
        p2wsh4_spk = GetScriptForDestination(WitnessV0ScriptHash(ws4));
        p2wsh2_spk = GetScriptForDestination(WitnessV0ScriptHash(ws2));

        CTransactionRef cb0 = m_coinbase_txns[0];
        fund_tx = MakeSignedCoinbaseSpend(cb0, {
            {5 * COIN, p2wsh4_spk},
            {5 * COIN, p2wsh4_spk},
            {5 * COIN, p2wsh4_spk},
            {5 * COIN, p2wsh4_spk},
            {5 * COIN, p2wsh4_spk},
        }, coinbaseKey);
        CreateAndProcessBlock({CMutableTransaction{*fund_tx}}, cb_spk, true);
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }

        tx_p_v3 = MakeP2WSHTx({{fund_tx, 0, wscript4}},
                              {{2 * COIN, p2wsh4_spk}, {3 * COIN, p2wsh4_spk}},
                              TRUC_VERSION, 1100);
        tx_pmal_v3 = MakeMalleatedCopy(tx_p_v3, wscript4);
        tx_j_v3 = MakeP2WSHTx({{tx_p_v3, 0, wscript4}},
                              {{2 * COIN - 2000, p2wsh4_spk}},
                              TRUC_VERSION, 200);
        tx_jdiag_v3 = MakeP2WSHTx({{tx_p_v3, 0, wscript4}},
                                  {{2 * COIN - 2900, p2wsh4_spk}},
                                  TRUC_VERSION, 900);
        tx_c_v3 = MakeP2WSHTx({{tx_p_v3, 1, wscript4}},
                              {{3 * COIN - 20000, p2wsh4_spk}},
                              TRUC_VERSION, 200);
        tx_j2_v3 = MakeP2WSHTx({{tx_j_v3, 0, wscript4}},
                               {{2 * COIN - 2000 - 1800, p2wsh4_spk}},
                               TRUC_VERSION, 200);

        tx_p_v2 = MakeP2WSHTx({{fund_tx, 1, wscript4}},
                              {{2 * COIN, p2wsh4_spk}, {3 * COIN, p2wsh4_spk}},
                              2, 1100);
        tx_pmal_v2 = MakeMalleatedCopy(tx_p_v2, wscript4);
        tx_j_v2 = MakeP2WSHTx({{tx_p_v2, 0, wscript4}},
                              {{2 * COIN - 102000, p2wsh4_spk}},
                              2, 99800);
        tx_c_v2 = MakeP2WSHTx({{tx_p_v2, 1, wscript4}},
                              {{3 * COIN - 20000, p2wsh4_spk}},
                              2, 200);

        tx_pe = MakeP2WSHTx({{fund_tx, 2, wscript4}},
                            {{5 * COIN, p2wsh4_spk}, {0, p2wsh2_spk}},
                            TRUC_VERSION, 200);
        tx_je_bad = MakeP2WSHTx({{tx_pe, 0, wscript4}},
                                {{5 * COIN - 2000, p2wsh4_spk}},
                                TRUC_VERSION, 200);
        tx_ce = MakeP2WSHTx({{tx_pe, 0, wscript4}, {tx_pe, 1, wscript2}},
                            {{5 * COIN - 5000, p2wsh4_spk}},
                            TRUC_VERSION, 200);

        tx_f1 = MakeP2WSHTx({{fund_tx, 3, wscript4}},
                            {{5 * COIN - 3200, p2wsh4_spk}},
                            2, 1000);
        tx_f2 = MakeP2WSHTx({{fund_tx, 4, wscript4}},
                            {{5 * COIN - 3000, p2wsh4_spk}},
                            2, 1000);

        tx_o1 = MakeFloodOrphan(0x01, p2wsh4_spk, 350000);
        tx_o2 = MakeFloodOrphan(0x02, p2wsh4_spk, 350000);
        tx_o3 = MakeFloodOrphan(0x03, p2wsh4_spk, 350000);

        block_opts.use_mempool = true;
        block_opts.block_min_fee_rate = CFeeRate{1000};
        block_opts.coinbase_output_script = cb_spk;
        block_opts.block_reserved_weight = MINIMUM_BLOCK_RESERVED_WEIGHT;
        block_opts.block_max_weight = MINIMUM_BLOCK_RESERVED_WEIGHT + 1600 * WITNESS_SCALE_FACTOR + 1;
        block_opts.test_block_validity = true;

        mining = interfaces::MakeMining(m_node, false);
        m_node.peerman.reset();
        CalibrateTrimLimit();
    }

    ~Harness()
    {
        TeardownNet();
        cur_tmpl.reset();
        mining.reset();
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        m_node.peerman.reset();
    }

    void SelectMode(bool v2, bool trim, bool reorg)
    {
        is_v2 = v2;
        is_trim = trim;
        is_reorg = reorg;
        if (is_v2) {
            tx_p = tx_p_v2;
            tx_pmal = tx_pmal_v2;
            tx_j = tx_j_v2;
            tx_jdiag = tx_jdiag_v3;
            tx_c = tx_c_v2;
            tx_j2 = tx_j2_v3;
        } else {
            tx_p = tx_p_v3;
            tx_pmal = tx_pmal_v3;
            tx_j = tx_j_v3;
            tx_jdiag = tx_jdiag_v3;
            tx_c = tx_c_v3;
            tx_j2 = tx_j2_v3;
        }
        auto& limit = const_cast<CTxMemPool::Options&>(m_node.mempool->m_opts).max_size_bytes;
        limit = is_trim ? trim_limit : DEFAULT_MAX_MEMPOOL_SIZE_MB * 1000000;
    }

    void CalibrateTrimLimit()
    {
        static size_t cached_trim{0};
        if (cached_trim > 0) {
            trim_limit = cached_trim;
            return;
        }
        auto& limit = const_cast<CTxMemPool::Options&>(m_node.mempool->m_opts).max_size_bytes;
        const size_t orig = limit;
        limit = SIZE_MAX;
        auto measure = [&](const std::vector<std::vector<CTransactionRef>>& pkgs) -> size_t {
            ClearMempoolFull();
            {
                LOCK(cs_main);
                for (const auto& pk : pkgs) {
                    if (pk.size() == 1) {
                        auto r = m_node.chainman->ProcessTransaction(pk[0], false);
                        if (r.m_result_type != MempoolAcceptResult::ResultType::VALID) std::abort();
                    } else {
                        auto r = ProcessNewPackage(m_node.chainman->ActiveChainstate(), *m_node.mempool, pk, false, std::nullopt);
                        if (!r.m_state.IsValid()) std::abort();
                    }
                }
            }
            size_t u = WITH_LOCK(m_node.mempool->cs, return m_node.mempool->DynamicMemoryUsage());
            ClearMempoolFull();
            return u;
        };
        size_t max_fit = 0;
        size_t min_over = SIZE_MAX;
        for (const auto& fit_case : std::vector<std::vector<std::vector<CTransactionRef>>>{
                 {{tx_f1}, {tx_f2}},
                 {{tx_p_v3, tx_c_v3}, {tx_f1}},
                 {{tx_p_v3, tx_c_v3}, {tx_f2}},
                 {{tx_p_v3, tx_j_v3}, {tx_f1}},
                 {{tx_p_v3, tx_j_v3}, {tx_f2}},
                 {{tx_p_v3, tx_jdiag_v3}},
             }) {
            max_fit = std::max(max_fit, measure(fit_case));
        }
        for (const auto& over_case : std::vector<std::vector<std::vector<CTransactionRef>>>{
                 {{tx_p_v3, tx_c_v3}, {tx_f1}, {tx_f2}},
                 {{tx_p_v3, tx_j_v3}, {tx_f1}, {tx_f2}},
                 {{tx_p_v3, tx_jdiag_v3}, {tx_f1}},
                 {{tx_p_v3, tx_jdiag_v3}, {tx_f2}},
             }) {
            min_over = std::min(min_over, measure(over_case));
        }
        if (max_fit >= min_over) std::abort();
        cached_trim = max_fit;
        trim_limit = max_fit;
        limit = orig;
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

    CBlock BuildBlockOn(const CBlockIndex* prev_idx, const uint256& prev_hash, int height, uint32_t prev_time, uint32_t nbits,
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
        cb.vout.emplace_back(GetBlockSubsidy(height, consensus), cb_spk);

        block.vtx.push_back(MakeTransactionRef(cb));
        for (const auto& tx : txns) block.vtx.push_back(tx);
        if (prev_idx != nullptr) {
            LOCK(cs_main);
            m_node.chainman->GenerateCoinbaseCommitment(block, prev_idx);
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
        blkA = BuildBlockOn(base_tip, base_hash, base_tip->nHeight + 1, base_time, nbits, {tx_p_v3, tx_j_v3});
        blkB1 = BuildBlockOn(base_tip, base_hash, base_tip->nHeight + 1, base_time, nbits, {});
        blkB2 = BuildBlockOn(nullptr, blkB1.GetHash(), base_tip->nHeight + 2, blkB1.nTime, nbits, {});
        blkB3 = BuildBlockOn(base_tip, blkB2.GetHash(), base_tip->nHeight + 3, blkB2.nTime, nbits, {tx_p_v3, tx_j_v3, tx_j2_v3});
        blkA_hash = blkA.GetHash();
        blkB1_hash = blkB1.GetHash();
        blkB2_hash = blkB2.GetHash();
        blkB3_hash = blkB3.GetHash();
    }

    void ClearMempoolFull()
    {
        {
            LOCK2(cs_main, m_node.mempool->cs);
            for (const auto& tx : {tx_j2_v3, tx_c_v3, tx_jdiag_v3, tx_j_v3, tx_p_v3,
                                   tx_c_v2, tx_j_v2, tx_p_v2,
                                   tx_ce, tx_je_bad, tx_pe, tx_f1, tx_f2}) {
                if (m_node.mempool->exists(tx->GetHash())) {
                    m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
                }
            }
            m_node.mempool->removeForBlock({});
        }
        int64_t saved = GetTime();
        SetMockTime(std::chrono::seconds{saved + 100 * 3600});
        (void)m_node.mempool->GetMinFee();
        SetMockTime(std::chrono::seconds{saved});
    }

    void TeardownNet()
    {
        if (m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (peerman && m_node.validation_signals) {
            m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        if (pH && peerman && !pH_fin) peerman->FinalizeNode(*pH);
        if (pA && peerman && !pA_fin) peerman->FinalizeNode(*pA);
        if (pPkg && peerman && !pPkg_fin) peerman->FinalizeNode(*pPkg);
        if (pObs && peerman && !pObs_fin) peerman->FinalizeNode(*pObs);
        pH = pA = pPkg = pObs = nullptr;
        pH_fin = pA_fin = pPkg_fin = pObs_fin = false;
        if (connman) connman->ClearTestNodes();
        peerman.reset();
        connman.reset();
    }

    CNode* MakePeer(ConnectionType ctype, bool do_verack)
    {
        CNode* node = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "",
                                ctype, false, 0};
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

    void StepPeer(CNode& node, bool sync_signals = false)
    {
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            node.fPauseSend = false;
            (void)connman->ProcessMessagesOnce(node);
        }
        if (sync_signals && m_node.validation_signals) {
            m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    }

    void DeliverMsgOnce(CNode& node, CSerializedNetMsg&& m, bool sync_signals = false)
    {
        connman->FlushSendBuffer(node);
        (void)connman->ReceiveMsgFrom(node, std::move(m));
        StepPeer(node, sync_signals);
    }

    void Reset(bool v2, bool trim, bool reorg)
    {
        TeardownNet();
        SelectMode(v2, trim, reorg);
        MakeRandDeterministicDANGEROUS(SeedNum(1));
        if (is_reorg) {
            BlockValidationState state;
            for (const uint256& h : {blkA_hash, blkB1_hash}) {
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
        }
        ClearMempoolFull();
        if (is_reorg) {
            BuildCandidateBlocks();
        }

        uint32_t tip_time = 0;
        {
            LOCK(cs_main);
            tip_time = m_node.chainman->ActiveChain().Tip()->GetBlockTime();
        }
        now = NodeSeconds{std::chrono::seconds{tip_time + 600}};
        ready_time = now;
        SetMockTime(now);
        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }

        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = false;
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        m_node.validation_signals->RegisterValidationInterface(peerman.get());

        pA = MakePeer(ConnectionType::OUTBOUND_FULL_RELAY, true);
        pH = MakePeer(ConnectionType::INBOUND, true);
        pPkg = MakePeer(ConnectionType::OUTBOUND_FULL_RELAY, true);
        pObs = MakePeer(ConnectionType::OUTBOUND_FULL_RELAY, false);
        pH_fin = pA_fin = pPkg_fin = pObs_fin = false;
        a_inflight.clear();
        last_req.clear();
        req_ticked = false;
        cur_tmpl.reset();
        tmpl_set.clear();
        ClearLogs();
    }

    void EnsureReadyTime()
    {
        if (now < ready_time) {
            now = ready_time;
            SetMockTime(now);
        }
    }

    std::string NameOfTx(const Txid& h) const
    {
        if (h == tx_p->GetHash()) return "P";
        if (h == tx_j->GetHash()) return "J";
        if (h == tx_jdiag->GetHash()) return "J_diag";
        if (h == tx_c->GetHash()) return "C";
        if (h == tx_j2->GetHash()) return "J2";
        if (h == tx_pe->GetHash()) return "Pe";
        if (h == tx_je_bad->GetHash()) return "Je_bad";
        if (h == tx_ce->GetHash()) return "Ce";
        if (h == tx_f1->GetHash()) return "F1";
        if (h == tx_f2->GetHash()) return "F2";
        return "";
    }

    void DoPollPeer(CNode& peer, bool is_a)
    {
        ClearLogs();
        EnsureReadyTime();
        if (req_ticked) {
            a_inflight.clear();
            req_ticked = false;
        }
        capture_logs = true;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(peer);
        }
        capture_logs = false;
        connman->FlushSendBuffer(peer);
        std::string w_needle = "Requesting wtx " + tx_p->GetWitnessHash().ToString() + " peer=" + std::to_string(peer.GetId());
        std::string t_needle = "Requesting tx " + tx_p->GetHash().ToString() + " peer=" + std::to_string(peer.GetId());
        last_req.clear();
        if (LogHas(w_needle)) {
            last_req.insert("Pw");
            if (is_a) a_inflight.insert("Pw");
        }
        if (LogHas(t_needle)) {
            last_req.insert("Pt");
            if (is_a) a_inflight.insert("Pt");
        }
    }

    bool ApplyAction(const char* act)
    {
        ClearLogs();
        last_req.clear();
        if (std::strcmp(act, "LinkHAnnounceP") == 0) {
            std::vector<CInv> vInv{{MSG_WTX, tx_p->GetWitnessHash().ToUint256()}};
            DeliverMsgOnce(*pH, NetMsg::Make(NetMsgType::INV, vInv));
            ready_time = std::max(ready_time, now + std::chrono::seconds{5});
            return true;
        }
        if (std::strcmp(act, "LinkAAnnounceP") == 0) {
            std::vector<CInv> vInv{{MSG_WTX, tx_p->GetWitnessHash().ToUint256()}};
            DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::INV, vInv));
            return true;
        }
        if (std::strcmp(act, "LinkAAnnounceC") == 0) {
            std::vector<CInv> vInv{{MSG_WTX, tx_c->GetWitnessHash().ToUint256()}};
            DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::INV, vInv));
            ready_time = std::max(ready_time, now + std::chrono::seconds{5});
            return true;
        }
        if (std::strcmp(act, "LinkGetReqH") == 0) {
            DoPollPeer(*pH, false);
            return true;
        }
        if (std::strcmp(act, "LinkGetReqA") == 0) {
            DoPollPeer(*pA, true);
            return true;
        }
        if (std::strcmp(act, "LinkTickReqTimeout") == 0) {
            now += std::chrono::seconds{65};
            SetMockTime(now);
            req_ticked = true;
            return true;
        }
        if (std::strcmp(act, "LinkANotFoundP") == 0) {
            std::vector<CInv> vInv;
            if (a_inflight.contains("Pt")) vInv.emplace_back(MSG_TX, tx_p->GetHash().ToUint256());
            if (a_inflight.contains("Pw")) vInv.emplace_back(MSG_WTX, tx_p->GetWitnessHash().ToUint256());
            if (!vInv.empty()) DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::NOTFOUND, vInv));
            a_inflight.clear();
            return true;
        }
        if (std::strcmp(act, "LinkASendPmal") == 0) {
            DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_pmal)));
            a_inflight.erase("Pt");
            return true;
        }
        if (std::strcmp(act, "LinkHSendC") == 0) {
            DeliverMsgOnce(*pH, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_c)));
            ready_time = std::max(ready_time, now + std::chrono::seconds{5});
            return true;
        }
        if (std::strcmp(act, "LinkReconsiderC") == 0) {
            StepPeer(*pH);
            StepPeer(*pA);
            return true;
        }
        if (std::strcmp(act, "LinkSendPH") == 0) {
            DeliverMsgOnce(*pH, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_p)));
            return true;
        }
        if (std::strcmp(act, "LinkSendPA") == 0) {
            DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_p)));
            a_inflight.clear();
            return true;
        }
        if (std::strcmp(act, "LinkAFloodOrph") == 0) {
            const CTransactionRef* chosen = &tx_o1;
            std::vector<std::string> cur;
            for (const auto& info : peerman->GetOrphanTransactions()) {
                if (!info.announcers.contains(pA->GetId())) continue;
                if (info.tx->GetWitnessHash() == tx_o1->GetWitnessHash()) cur.push_back("O1");
                else if (info.tx->GetWitnessHash() == tx_o2->GetWitnessHash()) cur.push_back("O2");
                else if (info.tx->GetWitnessHash() == tx_o3->GetWitnessHash()) cur.push_back("O3");
            }
            if (cur.empty()) {
                chosen = &tx_o1;
            } else {
                bool h1 = std::find(cur.begin(), cur.end(), "O1") != cur.end();
                bool h2 = std::find(cur.begin(), cur.end(), "O2") != cur.end();
                bool h3 = std::find(cur.begin(), cur.end(), "O3") != cur.end();
                if (!h1 && !h2 && h3) chosen = &tx_o1;
                else if (h1 && !h2 && !h3) chosen = &tx_o2;
                else if (!h1 && h2 && !h3) chosen = &tx_o3;
                else if (h1 && h2 && !h3) chosen = &tx_o3;
                else if (!h1 && h2 && h3) chosen = &tx_o1;
                else chosen = &tx_o2;
            }
            DeliverMsgOnce(*pA, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(**chosen)));
            return true;
        }
        if (std::strcmp(act, "LinkASendPJ") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_j)));
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_p)));
            a_inflight.erase("Pw");
            if (m_node.mempool->exists(tx_p->GetHash())) {
                a_inflight.clear();
            } else {
                pPkg->fDisconnect = true;
                peerman->FinalizeNode(*pPkg);
                pPkg = MakePeer(ConnectionType::OUTBOUND_FULL_RELAY, true);
            }
            return true;
        }
        if (std::strcmp(act, "LinkASendJDiag") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_jdiag)));
            return true;
        }
        if (std::strcmp(act, "LinkASendF1") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_f1)));
            return true;
        }
        if (std::strcmp(act, "LinkASendF2") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_f2)));
            return true;
        }
        if (std::strcmp(act, "LinkASendEphemeralBad") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_je_bad)));
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_pe)));
            return true;
        }
        if (std::strcmp(act, "LinkHSendEphemeralOk") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_ce)));
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_pe)));
            return true;
        }
        if (std::strcmp(act, "LinkRebuildTemplate") == 0) {
            cur_tmpl = mining->createNewBlock(block_opts, false);
            if (!cur_tmpl) std::abort();
            tmpl_set.clear();
            const auto& vtx = cur_tmpl->getBlock().vtx;
            for (size_t i = 1; i < vtx.size(); ++i) {
                std::string n = NameOfTx(vtx[i]->GetHash());
                if (!n.empty()) tmpl_set.insert(n);
            }
            return true;
        }
        if (std::strcmp(act, "LinkConnectBlkA") == 0) {
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkA), true, true, nullptr)) std::abort();
            if (m_node.validation_signals) m_node.validation_signals->SyncWithValidationInterfaceQueue();
            a_inflight.clear();
            req_ticked = false;
            return true;
        }
        if (std::strcmp(act, "LinkASendJ2") == 0) {
            DeliverMsgOnce(*pPkg, NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx_j2)));
            return true;
        }
        if (std::strcmp(act, "LinkReorgToBlkB2") == 0) {
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkB1), true, true, nullptr)) std::abort();
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkB2), true, true, nullptr)) std::abort();
            if (m_node.validation_signals) m_node.validation_signals->SyncWithValidationInterfaceQueue();
            a_inflight.clear();
            return true;
        }
        if (std::strcmp(act, "LinkConnectBlkB3") == 0) {
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blkB3), true, true, nullptr)) std::abort();
            if (m_node.validation_signals) m_node.validation_signals->SyncWithValidationInterfaceQueue();
            a_inflight.clear();
            req_ticked = false;
            return true;
        }
        return false;
    }

    Observed Observe()
    {
        Observed o;
        uint256 tip_h;
        {
            LOCK(cs_main);
            tip_h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
        }
        if (tip_h == base_hash) o.tip = "base";
        else if (tip_h == blkA_hash) o.tip = "blkA";
        else if (tip_h == blkB2_hash) o.tip = "blkB2";
        else if (tip_h == blkB3_hash) o.tip = "blkB3";
        else o.tip = "other";

        {
            LOCK(m_node.mempool->cs);
            for (const auto& [name, tx] : std::vector<std::pair<std::string, CTransactionRef>>{
                     {"P", tx_p}, {"J", tx_j}, {"J_diag", tx_jdiag}, {"C", tx_c}, {"J2", tx_j2},
                     {"Pe", tx_pe}, {"Je_bad", tx_je_bad}, {"Ce", tx_ce}, {"F1", tx_f1}, {"F2", tx_f2}}) {
                if (m_node.mempool->exists(tx->GetHash())) o.mp.insert(name);
            }
        }

        for (const auto& info : peerman->GetOrphanTransactions()) {
            const Wtxid& w = info.tx->GetWitnessHash();
            if (w == tx_c->GetWitnessHash()) {
                if (info.announcers.contains(pH->GetId())) o.c_orph.insert("H");
                if (info.announcers.contains(pA->GetId())) o.c_orph.insert("A");
            }
            if (info.announcers.contains(pA->GetId())) {
                if (w == tx_o1->GetWitnessHash()) o.adv_orph.insert("O1");
                else if (w == tx_o2->GetWitnessHash()) o.adv_orph.insert("O2");
                else if (w == tx_o3->GetWitnessHash()) o.adv_orph.insert("O3");
            }
        }

        o.tmpl = tmpl_set;
        o.req_sent = last_req;
        last_req.clear();
        std::vector<CInv> vInv;
        vInv.reserve(5);
        const bool probe_jebad = !is_v2 && !is_trim && !is_reorg && !o.mp.contains("Je_bad");
        const bool probe_p = !o.mp.contains("P");
        const bool probe_c = !o.mp.contains("C") && o.c_orph.empty();
        const bool probe_jdiag = !is_v2 && !o.mp.contains("J_diag");
        vInv.emplace_back(MSG_WTX, tx_pmal->GetWitnessHash().ToUint256());
        if (probe_jebad) vInv.emplace_back(MSG_WTX, tx_je_bad->GetWitnessHash().ToUint256());
        if (probe_p) vInv.emplace_back(MSG_WTX, tx_p->GetWitnessHash().ToUint256());
        if (probe_c) vInv.emplace_back(MSG_WTX, tx_c->GetWitnessHash().ToUint256());
        if (probe_jdiag) vInv.emplace_back(MSG_WTX, tx_jdiag->GetWitnessHash().ToUint256());
        ClearLogs();
        capture_logs = true;
        DeliverMsgOnce(*pObs, NetMsg::Make(NetMsgType::INV, vInv), false);
        capture_logs = false;
        const std::string peer_tail = " have peer=" + std::to_string(pObs->GetId());
        auto has_inv = [&](const CTransactionRef& tx) {
            return LogHas("got inv: wtx " + tx->GetWitnessHash().ToString() + peer_tail);
        };
        o.rej_pmal = has_inv(tx_pmal);
        o.rej_je_bad = probe_jebad ? has_inv(tx_je_bad) : false;
        if (probe_p) o.have_p = has_inv(tx_p);
        if (probe_c) o.have_c = has_inv(tx_c);
        if (probe_jdiag) o.have_jdiag = has_inv(tx_jdiag);
        o.conf_filt = (o.tip == "blkA" || o.tip == "blkB3") && o.have_p.value_or(false);
        return o;
    }
};

struct VarIdx {
    int req, tip, mp, cOrph, advOrph, rej, recons, tmpl, confFilt;
};

using ReqMap = std::map<std::pair<std::string, std::string>, std::string>;

Harness* g_core = nullptr;
size_t g_reset_count = 0;
constexpr size_t HARNESS_REFRESH_PERIOD = 50000;
VarIdx g_v;
bool g_is_v2 = false;
bool g_is_trim = false;
bool g_is_reorg = false;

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

void detect_mode()
{
    const char* cfg = std::getenv("TLAC_CFG");
    if (!cfg) cfg = std::getenv("PINNING_CFG");
    if (!cfg) cfg = std::getenv("TLAC_BFS_CFG");
    std::string name = cfg ? std::string(cfg) : std::string{};
    g_is_v2 = (name.find("v2_bip125") != std::string::npos);
    g_is_trim = (name.find("v3_truc_trim") != std::string::npos);
    g_is_reorg = (name.find("v3_truc_reorg") != std::string::npos);
}

void reset_harness()
{
    const size_t refresh = g_is_reorg ? 250 : HARNESS_REFRESH_PERIOD;
    if (++g_reset_count >= refresh) {
        delete g_core;
        g_core = new Harness();
        g_reset_count = 0;
    }
    g_core->Reset(g_is_v2, g_is_trim, g_is_reorg);
}

void on_exit_cleanup()
{
    delete g_core;
    g_core = nullptr;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(on_exit_cleanup);
    detect_mode();
    g_core = new Harness();

    tlac_common::init_model();
    g_v.req = tlac_common::var_index("req");
    g_v.tip = tlac_common::var_index("tip");
    g_v.mp = tlac_common::var_index("mp");
    g_v.cOrph = tlac_common::var_index("cOrph");
    g_v.advOrph = tlac_common::var_index("advOrph");
    g_v.rej = tlac_common::var_index("rej");
    g_v.recons = tlac_common::var_index("recons");
    g_v.tmpl = tlac_common::var_index("tmpl");
    g_v.confFilt = tlac_common::var_index("confFilt");
}

ReqMap extract_req(tlac_v v_req)
{
    ReqMap m;
    size_t n = tlac_v_len(v_req);
    for (size_t i = 0; i < n; ++i) {
        tlac_v k = tlac_v_fcn_key(v_req, i);
        tlac_v kp = 0, kh = 0;
        if (!tlac_common::fcn_try_get_int(k, 1, &kp) || !tlac_common::fcn_try_get_int(k, 2, &kh)) continue;
        tlac_v rv = tlac_v_fcn_val(v_req, i);
        tlac_v st = 0;
        if (tlac_common::rec_try_get(rv, "st", &st)) {
            m[{tlac_common::as_str(kp), tlac_common::as_str(kh)}] = tlac_common::as_str(st);
        }
    }
    return m;
}

bool check_refinement(const Observed& c, size_t step, const char* act, bool abort_on_mismatch,
                      const ReqMap& prev_req, ReqMap& cur_req_out)
{
    std::array<tlac_v, 32> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    cur_req_out = extract_req(vs[g_v.req]);
    std::set<std::string> m_req_sent;
    if (std::strcmp(act, "LinkGetReqH") == 0 || std::strcmp(act, "LinkGetReqA") == 0) {
        std::string p = (std::strcmp(act, "LinkGetReqH") == 0) ? "H" : "A";
        for (const char* h : {"Pt", "Pw"}) {
            auto key = std::make_pair(p, std::string(h));
            auto cit = cur_req_out.find(key);
            auto pit = prev_req.find(key);
            if (cit != cur_req_out.end() && cit->second == "REQ" &&
                (pit == prev_req.end() || pit->second != "REQ")) {
                m_req_sent.insert(h);
            }
        }
    }

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    auto m_mp = tlac_common::to_str_set(vs[g_v.mp]);
    auto m_corph = tlac_common::to_str_set(vs[g_v.cOrph]);
    auto m_adv = tlac_common::to_str_set(vs[g_v.advOrph]);
    m_adv.erase("C");
    auto m_rej = tlac_common::to_str_set(vs[g_v.rej]);
    auto m_recons = tlac_common::to_str_set(vs[g_v.recons]);
    auto m_tmpl = tlac_common::to_str_set(vs[g_v.tmpl]);
    bool m_cf = tlac_common::as_bool(vs[g_v.confFilt]);

    bool m_rej_pmal = m_rej.contains("P_mal");
    bool m_rej_je_bad = m_rej.contains("Je_bad");
    bool m_have_p = m_rej.contains("P") || m_recons.contains("P") || m_cf;
    bool m_have_c = m_rej.contains("C");
    bool m_have_jdiag = m_recons.contains("J_diag");

    bool ok = (m_tip == c.tip)
        && (m_mp == c.mp)
        && (m_corph == c.c_orph)
        && (m_adv == c.adv_orph)
        && (m_tmpl == c.tmpl)
        && (m_req_sent == c.req_sent)
        && (m_rej_pmal == c.rej_pmal)
        && (m_rej_je_bad == c.rej_je_bad)
        && (!c.have_p || *c.have_p == m_have_p)
        && (!c.have_c || *c.have_c == m_have_c)
        && (!c.have_jdiag || *c.have_jdiag == m_have_jdiag)
        && (m_cf == c.conf_filt);

    if (!ok) {
        return tlac_common::mismatch(
            abort_on_mismatch,
            "pinning step %zu (%s): mismatch "
            "model=(tip=%s mp=%s corph=%s adv=%s tmpl=%s req=%s pmal=%d jebad=%d hp=%d hc=%d hjd=%d cf=%d) "
            "core=(tip=%s mp=%s corph=%s adv=%s tmpl=%s req=%s pmal=%d jebad=%d hp=%d hc=%d hjd=%d cf=%d)",
            step, act,
            m_tip.c_str(), fmt_set(m_mp).c_str(), fmt_set(m_corph).c_str(), fmt_set(m_adv).c_str(), fmt_set(m_tmpl).c_str(), fmt_set(m_req_sent).c_str(),
            (int)m_rej_pmal, (int)m_rej_je_bad, (int)m_have_p, (int)m_have_c, (int)m_have_jdiag, (int)m_cf,
            c.tip.c_str(), fmt_set(c.mp).c_str(), fmt_set(c.c_orph).c_str(), fmt_set(c.adv_orph).c_str(), fmt_set(c.tmpl).c_str(), fmt_set(c.req_sent).c_str(),
            (int)c.rej_pmal, (int)c.rej_je_bad, c.have_p ? (int)*c.have_p : -1, c.have_c ? (int)*c.have_c : -1,
            c.have_jdiag ? (int)*c.have_jdiag : -1, (int)c.conf_filt);
    }
    return true;
}

struct BfsCtx : tlac_common::BfsStats {
    ReqMap prev_req;
};

int bfs_reset_cb(void* raw, size_t)
{
    auto* ctx = static_cast<BfsCtx*>(raw);
    reset_harness();
    ReqMap cur;
    bool ok = check_refinement(g_core->Observe(), 0, "Init", false, {}, cur);
    ctx->prev_req = std::move(cur);
    return ctx->record_check(ok);
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    auto* ctx = static_cast<BfsCtx*>(raw);
    if (!g_core->ApplyAction(act)) {
        tlac_common::mismatch(false, "unknown action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    ReqMap cur;
    bool ok = check_refinement(g_core->Observe(), step_idx, act, false, ctx->prev_req, cur);
    ctx->prev_req = std::move(cur);
    return ctx->record_check(ok);
}

int run_bfs_mode()
{
    BfsCtx ctx;
    return tlac_common::run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, nullptr, nullptr);
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    ReqMap prev_req;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            reset_harness();
            ReqMap cur;
            check_refinement(g_core->Observe(), 0, "Init", true, {}, cur);
            prev_req = std::move(cur);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act)) {
                tlac_common::mismatch(true, "unknown action: %s", act);
            }
            ReqMap cur;
            check_refinement(g_core->Observe(), step_idx, act, true, prev_req, cur);
            prev_req = std::move(cur);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
