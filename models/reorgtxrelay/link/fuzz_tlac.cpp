#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <consensus/validation.h>
#include <kernel/types.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/block_template_manager.h>
#include <node/protocol_version.h>
#include <node/txorphanage.h>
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
#include <test/util/txmempool.h>
#include <test/util/validation.h>
#include <txmempool.h>
#include <util/task_runner.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>
#include "../../../tools/fuzz_core_node_env.h"

#include <algorithm>
#include <array>
#include <deque>
#include <functional>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <set>
#include <string>
#include <vector>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"reorgtxrelay_fuzz_tlac"};
};

namespace {

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr size_t MAX_STEPS = 50;

struct SentMsg {
    std::string type;
    std::vector<unsigned char> data;
};
std::vector<SentMsg> g_sent;

class SigObserver final : public CValidationInterface {
public:
    std::map<uint256, std::string>* blk_names{nullptr};
    bool got_event{false};
    std::string last_event;

    void BlockConnected(const kernel::ChainstateRole&, const std::shared_ptr<const CBlock>& pblock, const CBlockIndex*) override
    {
        if (!blk_names) return;
        auto it = blk_names->find(pblock->GetHash());
        if (it != blk_names->end()) {
            got_event = true;
            last_event = "BlockConnected_" + it->second;
        }
    }

    void BlockDisconnected(const std::shared_ptr<const CBlock>&, const CBlockIndex*) override
    {
        got_event = true;
        last_event = "BlockDisconnected";
    }
};

CTransactionRef MakeSignedTx(const CTransactionRef& parent, uint32_t out_idx, const CScript& out_spk,
                             const std::vector<CAmount>& out_vals, const CKey& key,
                             uint32_t locktime = 0, uint32_t seq = CTxIn::MAX_SEQUENCE_NONFINAL)
{
    CMutableTransaction tx;
    tx.version = 2;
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

CTransactionRef MakeSignedTwoInTx(const CTransactionRef& p0, uint32_t idx0,
                                  const CTransactionRef& p1, uint32_t idx1,
                                  const CScript& out_spk, CAmount out_val, const CKey& key)
{
    CMutableTransaction tx;
    tx.version = 2;
    tx.vin.resize(2);
    tx.vin[0].prevout = COutPoint(p0->GetHash(), idx0);
    tx.vin[0].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vin[1].prevout = COutPoint(p1->GetHash(), idx1);
    tx.vin[1].nSequence = CTxIn::MAX_SEQUENCE_NONFINAL;
    tx.vout.emplace_back(out_val, out_spk);
    for (unsigned int i = 0; i < 2; ++i) {
        const auto& p = (i == 0) ? p0 : p1;
        uint32_t oi = (i == 0) ? idx0 : idx1;
        uint256 sighash = SignatureHash(p->vout[oi].scriptPubKey, tx, i, SIGHASH_ALL,
                                        p->vout[oi].nValue, SigVersion::BASE);
        std::vector<unsigned char> sig;
        if (!key.Sign(sighash, sig)) std::abort();
        sig.push_back(static_cast<unsigned char>(SIGHASH_ALL));
        tx.vin[i].scriptSig = CScript() << sig;
    }
    return MakeTransactionRef(tx);
}

struct CoreObs {
    std::string tip;
    std::set<std::string> mp;
    std::set<std::string> orph;
    std::string step_tag;
    std::string inv_res;
    std::set<std::string> getdata_reqs;
    std::string vs_event;
    bool did_recons{false};
};

struct Harness : ChainTestingSetup {
    tlac_core_env::ManualTaskRunner* runner{nullptr};
    SigObserver sig_obs;
    CKey key;
    CScript spk;
    FastRandomContext rng{true};
    NodeSeconds t0{std::chrono::seconds{1600000000}};
    NodeSeconds cur_mock{std::chrono::seconds{1600000060}};
    uint32_t block_tag{1};

    CBlockIndex* base_tip{nullptr};
    uint256 base_hash;

    std::map<std::string, CBlockIndex*> blk_idx;
    std::map<std::string, uint256> blk_hash;
    std::map<uint256, std::string> hash_to_blk;

    CTransactionRef fund_tx;
    std::map<std::string, CTransactionRef> txs;
    std::map<uint256, std::string> hash_to_tx;

    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    CNode* peer{nullptr};
    NodeId next_id{1};

    std::mutex log_mtx;
    bool capture_logs{false};
    std::vector<std::string> step_logs;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_registered{false};

    std::string last_step_tag{"init"};
    std::string last_inv_res;
    std::set<std::string> last_getdata;
    std::string last_vs_event;
    bool last_did_recons{false};

    Harness() : ChainTestingSetup{
        ChainType::REGTEST,
        TestOpts{.extra_args = {"-nodebuglogfile"}, .setup_net = false, .setup_validation_interface = false}}
    {
        auto tr = std::make_unique<tlac_core_env::ManualTaskRunner>();
        runner = tr.get();
        runner->auto_flush = true;
        m_node.validation_signals = std::make_unique<ValidationSignals>(std::move(tr));

        m_node.block_template_manager.reset();
        m_node.chainman.reset();
        bilingual_str error{};
        m_node.mempool = std::make_unique<CTxMemPool>(MemPoolOptionsForTest(m_node), error);
        if (!error.empty()) std::abort();
        m_make_chainman();
        CreateBlockTemplateManager();
        LoadVerifyActivateChainstate();

        m_node.netgroupman = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
        m_node.addrman = std::make_unique<AddrMan>(*m_node.netgroupman, true, 0);

        constexpr std::array<unsigned char, 32> vchKey = {
            {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}};
        key.Set(vchKey.begin(), vchKey.end(), true);
        spk = GetScriptForRawPubKey(key.GetPubKey());

        SetMockTime(t0);

        CTransactionRef cb0;
        for (int i = 0; i < COINBASE_MATURITY; ++i) {
            CBlockIndex* prev = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            CBlock blk = BuildBlockOn(prev, {});
            if (i == 0) cb0 = blk.vtx[0];
            auto pblk = std::make_shared<const CBlock>(blk);
            if (!m_node.chainman->ProcessNewBlock(pblk, true, true, nullptr)) std::abort();
        }

        fund_tx = MakeSignedTx(cb0, 0, spk, {10 * COIN, 10 * COIN, 10 * COIN, 10 * COIN}, key);
        {
            CBlockIndex* prev = WITH_LOCK(cs_main, return m_node.chainman->ActiveChain().Tip());
            CBlock blk = BuildBlockOn(prev, {fund_tx});
            auto pblk = std::make_shared<const CBlock>(blk);
            if (!m_node.chainman->ProcessNewBlock(pblk, true, true, nullptr)) std::abort();
        }
        runner->flush();

        {
            LOCK(cs_main);
            base_tip = m_node.chainman->ActiveChain().Tip();
            base_hash = base_tip->GetBlockHash();
        }
        blk_idx["base"] = base_tip;
        blk_hash["base"] = base_hash;

        CTransactionRef txA = MakeSignedTx(fund_tx, 0, spk, {10 * COIN - 10000}, key, 102);
        CTransactionRef cA = MakeSignedTx(txA, 0, spk, {10 * COIN - 20000}, key);
        CTransactionRef txB = MakeSignedTx(fund_tx, 1, spk, {5 * COIN, 5 * COIN - 10000}, key);
        CTransactionRef txSp = MakeSignedTwoInTx(txB, 0, fund_tx, 2, spk, 15 * COIN - 10000, key);
        CTransactionRef cB = MakeSignedTx(txB, 0, spk, {5 * COIN - 10000}, key);
        CTransactionRef txConf = MakeSignedTx(fund_tx, 2, spk, {10 * COIN - 10000}, key);
        CTransactionRef txLow = MakeSignedTx(fund_tx, 3, spk, {10 * COIN}, key);
        CTransactionRef cLow = MakeSignedTx(txLow, 0, spk, {10 * COIN - 50000}, key);

        txs = {
            {"txA", txA}, {"cA", cA},
            {"txB", txB}, {"txSp", txSp}, {"cB", cB}, {"txConf", txConf},
            {"txLow", txLow}, {"cLow", cLow}
        };
        for (const auto& [name, tx] : txs) {
            hash_to_tx[tx->GetHash().ToUint256()] = name;
            hash_to_tx[tx->GetWitnessHash().ToUint256()] = name;
        }

        if (m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*m_node.chainman).JumpOutOfIbd();
        }

        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            if (!capture_logs) return;
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.push_back(s);
        });
        log_registered = true;

        CaptureMessage = [](const CAddress&, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({type, {data.begin(), data.end()}});
        };

        sig_obs.blk_names = &hash_to_blk;
        runner->auto_flush = false;
    }

    ~Harness()
    {
        TeardownNet();
        if (log_registered) {
            LogInstance().DeleteCallback(log_it);
            log_registered = false;
        }
    }

    CBlock BuildBlockOn(const CBlockIndex* parent, const std::vector<CTransactionRef>& txns)
    {
        const auto& consensus = m_node.chainman->GetConsensus();
        CBlock block;
        block.nVersion = 0x20000000;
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

    CAddress RandAddr()
    {
        CAddress a;
        do {
            a = CAddress{CService{CNetAddr{in_addr{rng.rand32()}}, 8333}, SERVICES};
        } while (!a.IsRoutable());
        return a;
    }

    void TeardownNet()
    {
        if (m_node.validation_signals) {
            m_node.validation_signals->UnregisterValidationInterface(&sig_obs);
            if (peerman) m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        if (peer && peerman) {
            peerman->FinalizeNode(*peer);
        }
        if (connman) {
            connman->ClearTestNodes();
        }
        peer = nullptr;
        peerman.reset();
        connman.reset();
    }

    void SetupNet()
    {
        SetMockTime(t0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *m_node.addrman, *m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *m_node.addrman, nullptr, *m_node.chainman, *m_node.mempool, *m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());
        connman->SetCaptureMessages(true);

        CNodeOptions node_opts{};
        peer = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "",
                         ConnectionType::OUTBOUND_FULL_RELAY, false, 0, std::move(node_opts)};
        peerman->InitializeNode(*peer, SERVICES);
        connman->AddTestNode(*peer);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*peer);
        }
        Deliver(NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                             int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                             uint64_t{rng.rand64() | 1}, std::string{}, int32_t{100}, true));
        Deliver(NetMsg::Make(NetMsgType::WTXIDRELAY));
        Deliver(NetMsg::Make(NetMsgType::VERACK));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 16; ++i) {
                peer->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*peer)) break;
            }
            peerman->SendMessages(*peer);
        }
        if (!peer->fSuccessfullyConnected || peer->fDisconnect) std::abort();

        cur_mock = t0 + std::chrono::seconds{60};
        SetMockTime(cur_mock);
        g_sent.clear();
        connman->FlushSendBuffer(*peer);

        m_node.validation_signals->RegisterValidationInterface(&sig_obs);
        m_node.validation_signals->RegisterValidationInterface(peerman.get());
    }

    void Deliver(CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(*peer);
        (void)connman->ReceiveMsgFrom(*peer, std::move(m));
    }

    bool IsFailed(CBlockIndex* idx)
    {
        if (!idx) return true;
        LOCK(cs_main);
        return (idx->nStatus & (BLOCK_FAILED_VALID | BLOCK_FAILED_CHILD)) != 0;
    }

    void ClearMempool()
    {
        LOCK2(cs_main, m_node.mempool->cs);
        for (const auto& name : {"cA", "txA", "cB", "txSp", "txB", "txConf", "cLow", "txLow"}) {
            const auto& tx = txs.at(name);
            if (m_node.mempool->exists(tx->GetHash())) {
                m_node.mempool->removeRecursive(*tx, MemPoolRemovalReason::REPLACED);
            }
        }
    }

    void Reset()
    {
        TeardownNet();
        runner->auto_flush = true;
        runner->flush();
        BlockValidationState state;
        for (const auto& root : {"b1", "f1", "s1", "fc1", "e1", "blkLow"}) {
            auto it = blk_idx.find(root);
            if (it != blk_idx.end() && it->second != nullptr && !IsFailed(it->second)) {
                m_node.chainman->ActiveChainstate().InvalidateBlock(state, it->second);
            }
        }
        runner->flush();
        {
            LOCK(cs_main);
            if (m_node.chainman->ActiveChain().Tip()->GetBlockHash() != base_hash) std::abort();
        }
        ClearMempool();
        runner->flush();
        runner->auto_flush = false;
        sig_obs.got_event = false;
        sig_obs.last_event.clear();
        SetupNet();
        last_step_tag = "init";
        last_inv_res.clear();
        last_getdata.clear();
        last_vs_event.clear();
        last_did_recons = false;
    }

    CBlockIndex* EnsureBlock(const std::string& name, const std::string& parent_name, const std::vector<CTransactionRef>& txns, const std::string& child_to_hold = "")
    {
        auto it = blk_idx.find(name);
        if (it == blk_idx.end()) {
            CBlock blk = BuildBlockOn(blk_idx.at(parent_name), txns);
            uint256 h = blk.GetHash();
            blk_hash[name] = h;
            hash_to_blk[h] = name;
            auto pblk = std::make_shared<const CBlock>(blk);
            if (!m_node.chainman->ProcessNewBlock(pblk, true, true, nullptr)) std::abort();
            CBlockIndex* idx = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(h));
            blk_idx[name] = idx;
            return idx;
        }
        {
            LOCK(cs_main);
            m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(it->second);
            m_node.chainman->RecalculateBestHeader();
        }
        if (!child_to_hold.empty()) {
            auto cit = blk_idx.find(child_to_hold);
            if (cit != blk_idx.end() && cit->second != nullptr) {
                BlockValidationState hold_state;
                m_node.chainman->ActiveChainstate().InvalidateBlock(hold_state, cit->second);
            }
        }
        BlockValidationState state;
        m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        return it->second;
    }

    void MineSingle(const std::string& name, const std::string& parent_name, const std::vector<CTransactionRef>& txns, const std::string& child_to_hold = "")
    {
        EnsureBlock(name, parent_name, txns, child_to_hold);
        last_step_tag = "mine";
    }

    void InvalidateBranch(const std::string& root_name, bool allow_limit_flush = false)
    {
        runner->flush_limit = allow_limit_flush ? 11 : 0;
        BlockValidationState state;
        m_node.chainman->ActiveChainstate().InvalidateBlock(state, blk_idx.at(root_name));
        runner->flush_limit = 0;
        last_step_tag = "inval";
    }

    void ReorgToFc3()
    {
        if (blk_idx.find("fc1") == blk_idx.end()) {
            CBlock b1 = BuildBlockOn(base_tip, {txs.at("txConf")});
            blk_hash["fc1"] = b1.GetHash();
            hash_to_blk[b1.GetHash()] = "fc1";
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b1), true, true, nullptr)) std::abort();
            blk_idx["fc1"] = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(b1.GetHash()));

            CBlock b2 = BuildBlockOn(blk_idx.at("fc1"), {});
            blk_hash["fc2"] = b2.GetHash();
            hash_to_blk[b2.GetHash()] = "fc2";
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b2), true, true, nullptr)) std::abort();
            blk_idx["fc2"] = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(b2.GetHash()));

            CBlock b3 = BuildBlockOn(blk_idx.at("fc2"), {});
            blk_hash["fc3"] = b3.GetHash();
            hash_to_blk[b3.GetHash()] = "fc3";
            if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b3), true, true, nullptr)) std::abort();
            blk_idx["fc3"] = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(b3.GetHash()));
        } else {
            {
                LOCK(cs_main);
                m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(blk_idx.at("fc1"));
                m_node.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        }
        last_step_tag = "reorg";
    }

    void MineDeep11()
    {
        runner->auto_flush = true;
        if (blk_idx.find("deep11") == blk_idx.end()) {
            CBlockIndex* prev = blk_idx.at("blkLow");
            for (int i = 2; i <= 11; ++i) {
                std::string nm = (i == 11) ? "deep11" : ("d" + std::to_string(i));
                CBlock blk = BuildBlockOn(prev, {});
                uint256 h = blk.GetHash();
                blk_hash[nm] = h;
                if (!m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(blk), true, true, nullptr)) std::abort();
                prev = WITH_LOCK(cs_main, return m_node.chainman->m_blockman.LookupBlockIndex(h));
                blk_idx[nm] = prev;
            }
        } else {
            {
                LOCK(cs_main);
                m_node.chainman->ActiveChainstate().ResetBlockFailureFlags(blk_idx.at("d2"));
                m_node.chainman->RecalculateBestHeader();
            }
            BlockValidationState state;
            m_node.chainman->ActiveChainstate().ActivateBestChain(state);
        }
        runner->flush();
        runner->auto_flush = false;
        last_step_tag = "mine";
    }

    void RecvInv(const std::string& tx_name)
    {
        const auto& tx = txs.at(tx_name);
        {
            std::lock_guard<std::mutex> lk(log_mtx);
            step_logs.clear();
            capture_logs = true;
        }
        std::vector<CInv> vInv;
        vInv.emplace_back(MSG_WTX, tx->GetWitnessHash().ToUint256());
        Deliver(NetMsg::Make(NetMsgType::INV, vInv));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peer->fPauseSend = false;
            connman->ProcessMessagesOnce(*peer);
        }
        std::string res = "unknown";
        {
            std::lock_guard<std::mutex> lk(log_mtx);
            capture_logs = false;
            for (const auto& line : step_logs) {
                if (line.find("got inv:") != std::string::npos) {
                    if (line.find(" have peer=") != std::string::npos) res = "have";
                    else if (line.find(" new peer=") != std::string::npos) res = "new";
                }
            }
        }
        last_step_tag = "inv";
        last_inv_res = res;
    }

    void GetRequestsToSend()
    {
        cur_mock += std::chrono::seconds{3};
        SetMockTime(cur_mock);
        g_sent.clear();
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*peer);
        }
        connman->FlushSendBuffer(*peer);
        last_getdata.clear();
        for (const auto& m : g_sent) {
            if (m.type != NetMsgType::GETDATA) continue;
            DataStream ds{m.data};
            std::vector<CInv> vInv;
            ds >> vInv;
            for (const auto& inv : vInv) {
                if (!inv.IsGenTxMsg()) continue;
                auto it = hash_to_tx.find(inv.hash);
                if (it != hash_to_tx.end()) {
                    last_getdata.insert(it->second);
                }
            }
        }
        last_step_tag = "getreq";
    }

    void RecvTx(const std::string& tx_name)
    {
        const auto& tx = txs.at(tx_name);
        Deliver(NetMsg::Make(NetMsgType::TX, TX_WITH_WITNESS(*tx)));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peer->fPauseSend = false;
            connman->ProcessMessagesOnce(*peer);
        }
        last_step_tag = "tx";
    }

    void ProcessOrphanTx()
    {
        bool worked = false;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peer->fPauseSend = false;
            worked = connman->ProcessMessagesOnce(*peer);
        }
        last_did_recons = worked;
        last_step_tag = "recons";
    }

    void VsDispatch()
    {
        sig_obs.got_event = false;
        sig_obs.last_event.clear();
        while (!runner->q.empty() && !sig_obs.got_event) {
            runner->step_one();
        }
        last_vs_event = sig_obs.got_event ? sig_obs.last_event : "empty";
        last_step_tag = "vs";
    }

    bool FlushNoopTail()
    {
        sig_obs.got_event = false;
        sig_obs.last_event.clear();
        runner->flush();
        return !sig_obs.got_event;
    }

    CoreObs Observe(const std::set<std::string>& scen_txs)
    {
        CoreObs o;
        o.tip = "unknown";
        {
            LOCK(cs_main);
            uint256 h = m_node.chainman->ActiveChain().Tip()->GetBlockHash();
            for (const auto& [nm, bh] : blk_hash) {
                if (bh == h) {
                    o.tip = nm;
                    break;
                }
            }
        }
        for (const auto& nm : scen_txs) {
            if (m_node.mempool->exists(txs.at(nm)->GetHash())) {
                o.mp.insert(nm);
            }
        }
        for (const auto& info : peerman->GetOrphanTransactions()) {
            auto it = hash_to_tx.find(info.tx->GetWitnessHash().ToUint256());
            if (it != hash_to_tx.end() && scen_txs.count(it->second)) {
                o.orph.insert(it->second);
            }
        }
        o.step_tag = last_step_tag;
        o.inv_res = last_inv_res;
        o.getdata_reqs = last_getdata;
        o.vs_event = last_vs_event;
        o.did_recons = last_did_recons;
        return o;
    }
};

struct VarIdx {
    int tip{-1};
    int mp{-1};
    int orph{-1};
    int sigQ{-1};
    int obs{-1};
};

Harness* g_core = nullptr;
VarIdx g_v;
const std::set<std::string> kScenTxs = {"txA", "cA", "txB", "cB", "txLow", "cLow"};
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};
bool g_ran_bfs{false};

std::set<std::string> read_str_set(tlac_v v)
{
    std::set<std::string> out;
    size_t n = tlac_v_len(v);
    for (size_t i = 0; i < n; ++i) {
        out.insert(tlac_common::as_str(tlac_v_set_elem(v, i)));
    }
    return out;
}

std::string fmt_set(const std::set<std::string>& s)
{
    std::string r = "{";
    bool first = true;
    for (const auto& x : s) {
        if (!first) r += ",";
        r += x;
        first = false;
    }
    r += "}";
    return r;
}

void dump_stats()
{
    if (g_ran_bfs) return;
    if (!tlac_common::env_flag("TLAC_STATS", false)) return;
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

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(dump_stats);
    g_core = new Harness();
    tlac_common::init_model();
    g_v.tip = tlac_common::var_index("tip");
    g_v.mp = tlac_common::var_index("mp");
    g_v.orph = tlac_common::var_index("orph");
    g_v.sigQ = tlac_common::var_index("sigQ");
    g_v.obs = tlac_common::var_index("obs");
}

std::string tuple_str(tlac_v tup, int64_t idx1)
{
    tlac_v elem = 0;
    if (!tlac_common::fcn_try_get_int(tup, idx1, &elem)) return "";
    return tlac_common::as_str(elem);
}

bool apply_obs_action()
{
    tlac_v vobs = tlac_common::cur_var(g_v.obs);
    std::string tag = tuple_str(vobs, 1);
    if (tag == "inv") {
        g_core->RecvInv(tuple_str(vobs, 2));
        return true;
    }
    if (tag == "getreq") {
        g_core->GetRequestsToSend();
        return true;
    }
    if (tag == "tx") {
        g_core->RecvTx(tuple_str(vobs, 2));
        return true;
    }
    if (tag == "recons") {
        g_core->ProcessOrphanTx();
        return true;
    }
    if (tag == "vs") {
        g_core->VsDispatch();
        return true;
    }
    if (tag == "mine") {
        std::string b = tuple_str(vobs, 2);
        if (b == "b1") g_core->MineSingle("b1", "base", {}, "b2");
        else if (b == "b2") g_core->MineSingle("b2", "b1", {g_core->txs.at("txA")});
        else if (b == "f1") g_core->MineSingle("f1", "base", {});
        else if (b == "s1") g_core->MineSingle("s1", "base", {g_core->txs.at("txB")}, "s2");
        else if (b == "s2") g_core->MineSingle("s2", "s1", {g_core->txs.at("txSp")});
        else if (b == "e1") g_core->MineSingle("e1", "base", {});
        else if (b == "blkLow") g_core->MineSingle("blkLow", "base", {g_core->txs.at("txLow")}, "d2");
        else if (b == "deep11") g_core->MineDeep11();
        else return false;
        return true;
    }
    if (tag == "inval") {
        std::string b = tuple_str(vobs, 2);
        if (b == "b1" || b == "f1" || b == "e1" || b == "blkLow") g_core->InvalidateBranch(b, false);
        else if (b == "deep11") g_core->InvalidateBranch("blkLow", true);
        else return false;
        return true;
    }
    if (tag == "reorg") {
        g_core->ReorgToFc3();
        return true;
    }
    return false;
}

bool check_refinement(const CoreObs& c, size_t step, const char* act, bool abort_on_mismatch)
{
    std::array<tlac_v, 16> vs{};
    tlac_common::read_cur_vars(vs.data(), static_cast<int>(vs.size()));

    std::string m_tip = tlac_common::as_str(vs[g_v.tip]);
    std::set<std::string> m_mp = read_str_set(vs[g_v.mp]);
    std::set<std::string> m_orph = read_str_set(vs[g_v.orph]);
    tlac_v vobs = vs[g_v.obs];
    std::string tag = tuple_str(vobs, 1);

    if (m_tip != c.tip || m_mp != c.mp || m_orph != c.orph) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "reorgtxrelay state mismatch step %zu (%s): "
                                     "model=(tip=%s mp=%s orph=%s) core=(tip=%s mp=%s orph=%s)",
                                     step, act,
                                     m_tip.c_str(), fmt_set(m_mp).c_str(), fmt_set(m_orph).c_str(),
                                     c.tip.c_str(), fmt_set(c.mp).c_str(), fmt_set(c.orph).c_str());
    }

    if (tag == "inv") {
        std::string exp_res = tuple_str(vobs, 3);
        if (exp_res != c.inv_res) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "reorgtxrelay inv mismatch step %zu (%s): model=%s core=%s",
                                         step, act, exp_res.c_str(), c.inv_res.c_str());
        }
    } else if (tag == "getreq") {
        tlac_v elem = 0;
        std::set<std::string> exp_reqs;
        if (tlac_common::fcn_try_get_int(vobs, 2, &elem)) {
            exp_reqs = read_str_set(elem);
        }
        if (exp_reqs != c.getdata_reqs) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "reorgtxrelay getreq mismatch step %zu (%s): model=%s core=%s",
                                         step, act, fmt_set(exp_reqs).c_str(), fmt_set(c.getdata_reqs).c_str());
        }
    } else if (tag == "recons") {
        if (!c.did_recons) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "reorgtxrelay recons mismatch step %zu (%s): model expected work, core did_recons=0",
                                         step, act);
        }
    } else if (tag == "vs") {
        std::string exp_vs = tuple_str(vobs, 2);
        if (exp_vs != c.vs_event) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "reorgtxrelay vs mismatch step %zu (%s): model=%s core=%s",
                                         step, act, exp_vs.c_str(), c.vs_event.c_str());
        }
    }

    if (tlac_v_len(vs[g_v.sigQ]) == 0) {
        if (!g_core->FlushNoopTail()) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "reorgtxrelay unexpected pending vs event step %zu (%s): core=%s",
                                         step, act, g_core->sig_obs.last_event.c_str());
        }
    }

    return true;
}

int bfs_reset_cb(void* raw, size_t)
{
    g_core->Reset();
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(
        check_refinement(g_core->Observe(kScenTxs), 0, "Init", false));
}

int bfs_step_cb(void* raw, const char* act, size_t step_idx, size_t)
{
    if (!apply_obs_action()) {
        tlac_common::mismatch(false, "unknown obs action: %s", act);
        return TLAC_BFS_CB_STOP;
    }
    return static_cast<tlac_common::BfsStats*>(raw)->record_check(
        check_refinement(g_core->Observe(kScenTxs), step_idx, act, false));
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
            check_refinement(g_core->Observe(kScenTxs), 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!apply_obs_action()) {
                tlac_common::mismatch(true, "unknown obs action: %s", act);
            }
            check_refinement(g_core->Observe(kScenTxs), step_idx, act, true);
            reached = step_idx;
            return true;
        });
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return rc;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
