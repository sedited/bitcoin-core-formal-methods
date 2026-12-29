#include "../../../tools/fuzz_tlac_common.h"
#include "blockdownload_cfg.h"
#include "fuzz_tlac_np.h"

#include <addrman.h>
#include <blockencodings.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <net.h>
#include <net_permissions.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/blockstorage.h>
#include <node/kernel_notifications.h>
#include <node/block_template_manager.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <util/fs.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"blockdownload_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr int N_BLOCKS{BD_N_BLOCKS};
constexpr int W_WINDOW{BD_W_WINDOW};
constexpr bool NEAR_TIP{BD_NEAR_TIP != 0};
constexpr int MAX_CMPCT{BD_MAX_CMPCT};
constexpr int MAX_REJECT{BD_MAX_REJECT};
constexpr int CORE_WINDOW{1024};
constexpr size_t MAX_STEPS{120};

struct CmpctBuilder : public CBlockHeaderAndShortTxIDs {
    CmpctBuilder(const CBlock& b, uint64_t n) : CBlockHeaderAndShortTxIDs(b, n) {}
    void Set(std::vector<uint64_t> sids, std::vector<PrefilledTransaction> pre)
    {
        shorttxids = std::move(sids);
        prefilledtxn = std::move(pre);
    }
};

struct PeerObs {
    bool conn{false};
    bool ready{false};
    int best{0};
    int unk{0};
    std::vector<int> q;
    bool operator==(const PeerObs& o) const = default;
};

struct ObsState {
    std::vector<int> have;
    std::map<int, std::vector<std::string>> fl;
    std::map<std::string, PeerObs> peers;
    std::map<std::string, bool> stalling;
    std::string act;
    std::string act_p;
    int act_b{0};
    std::string act_o;
    bool act_ok{true};

    bool eq_core(const ObsState& o) const
    {
        return have == o.have && fl == o.fl && peers == o.peers && stalling == o.stalling;
    }
};

std::vector<std::pair<std::string, int>> g_peer_cfg;
std::set<std::string> g_unready_peers;
bool g_mut_nodltimeout{false};

int model_to_chain_off(int b)
{
    if (b <= 0) return 0;
    if (W_WINDOW < CORE_WINDOW && b > W_WINDOW) {
        return CORE_WINDOW + (b - W_WINDOW);
    }
    return b;
}

int chain_off_to_model(int off)
{
    if (off <= 0) return 0;
    if (W_WINDOW < CORE_WINDOW) {
        if (off <= W_WINDOW) return off;
        if (off > CORE_WINDOW) return W_WINDOW + (off - CORE_WINDOW);
        return -off;
    }
    return off;
}

int chain_total_blocks()
{
    return (W_WINDOW < CORE_WINDOW && N_BLOCKS > W_WINDOW) ? (CORE_WINDOW + (N_BLOCKS - W_WINDOW)) : N_BLOCKS;
}

struct FastTestingSetup : public ChainTestingSetup {
    explicit FastTestingSetup(TestOpts opts) : ChainTestingSetup(ChainType::REGTEST, opts)
    {
        m_node.block_template_manager.reset();
        m_node.chainman.reset();
        ChainstateManager::Options c_opts{
            .chainparams = Params(),
            .datadir = m_args.GetDataDirNet(),
            .check_block_index = 0,
            .notifications = *m_node.notifications,
            .signals = m_node.validation_signals.get(),
            .worker_threads_num = 0,
            .prevoutfetch_threads_num = 0,
        };
        const node::BlockManager::Options b_opts{
            .chainparams = c_opts.chainparams,
            .blocks_dir = m_args.GetBlocksDirPath(),
            .notifications = c_opts.notifications,
            .block_tree_db_params = DBParams{
                .path = m_args.GetDataDirNet() / "blocks" / "index",
                .cache_bytes = m_kernel_cache_sizes.block_tree_db,
                .memory_only = true,
            },
        };
        m_node.chainman = std::make_unique<ChainstateManager>(*Assert(m_node.shutdown_signal), c_opts, b_opts);
        LoadVerifyActivateChainstate();
        m_node.netgroupman = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
        m_node.addrman = std::make_unique<AddrMan>(*m_node.netgroupman, false, 0);
    }
};

struct CoreHarness {
    std::unique_ptr<FastTestingSetup> fx;
    int base_height{0};
    int beh_id{0};
    size_t iters_in_fx{0};
    bool chain_dirty{true};
    std::vector<Txid> mature_cbs;
    std::vector<CBlock> chain_blocks;
    std::vector<CBlock> blocks;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::map<std::string, CNode*> peers;
    std::map<std::string, NodeId> peer_ids;
    std::map<std::string, int> last_best;
    std::map<std::string, std::set<int>> has_partial;
    NodeId next_id{0};
    NodeSeconds now{};

    CoreHarness()
    {
        init_pid_tmp("bd_tmp");
        RecreateFx();
    }

    ~CoreHarness()
    {
        End();
        fx.reset();
        cleanup_pid_tmp();
    }

    CBlock MineEmptyBlock(const uint256& prev_hash, int height, uint32_t prev_time, uint32_t nbits, int tag, const Txid* spend_cb)
    {
        const auto& consensus = Params().GetConsensus();
        CBlock b;
        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << height << tag << OP_0;
        cb.vout.resize(1);
        cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
        cb.vout[0].nValue = GetBlockSubsidy(height, consensus);
        b.nVersion = 0x20000000;
        b.hashPrevBlock = prev_hash;
        b.nTime = prev_time + 1;
        b.nBits = nbits;
        b.nNonce = 0;
        b.vtx.push_back(MakeTransactionRef(std::move(cb)));
        if (spend_cb) {
            CMutableTransaction tx;
            tx.version = 2;
            tx.vin.resize(1);
            tx.vin[0].prevout = COutPoint(*spend_cb, 0);
            tx.vout.resize(1);
            tx.vout[0].scriptPubKey = CScript() << OP_TRUE;
            tx.vout[0].nValue = 49 * COIN;
            b.vtx.push_back(MakeTransactionRef(std::move(tx)));
        }
        b.hashMerkleRoot = BlockMerkleRoot(b);
        while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) ++b.nNonce;
        return b;
    }

    void RecreateFx()
    {
        End();
        if (fx) {
            if (fx->m_node.validation_signals) {
                fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            fx->m_node.peerman.reset();
        }
        fx.reset();
        TestOpts o;
        o.extra_args = {"-nodebuglogfile"};
        fx = std::make_unique<FastTestingSetup>(o);
        iters_in_fx = 0;
        beh_id = 0;
        next_id = 0;
        chain_dirty = true;
        mature_cbs.clear();
        if (MAX_CMPCT > 0) {
            int pre = 100 + N_BLOCKS;
            for (int i = 0; i < pre; ++i) {
                uint256 ph;
                int h = 0;
                uint32_t pt = 0, nb = 0;
                {
                    LOCK(cs_main);
                    const CBlockIndex* tip = fx->m_node.chainman->ActiveChain().Tip();
                    ph = tip->GetBlockHash();
                    h = tip->nHeight + 1;
                    pt = tip->GetBlockTime();
                    nb = tip->nBits;
                }
                CBlock b = MineEmptyBlock(ph, h, pt, nb, 0, nullptr);
                if (i < N_BLOCKS) mature_cbs.push_back(b.vtx[0]->GetHash());
                bool nb_out = false;
                fx->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b), true, true, &nb_out);
            }
        }
    }

    void MineFromTip()
    {
        int total = chain_total_blocks();
        chain_blocks.clear();
        chain_blocks.resize(total + 1);
        blocks.clear();
        blocks.resize(N_BLOCKS + 1);
        uint256 prev_hash;
        uint32_t prev_time = 0;
        uint32_t nbits = 0;
        {
            LOCK(cs_main);
            const CBlockIndex* tip = fx->m_node.chainman->ActiveChain().Tip();
            base_height = tip->nHeight;
            prev_hash = tip->GetBlockHash();
            prev_time = tip->GetBlockTime();
            nbits = tip->nBits;
        }
        ++beh_id;
        for (int off = 1; off <= total; ++off) {
            int mb = chain_off_to_model(off);
            const Txid* spend = (MAX_CMPCT > 0 && mb >= 1 && mb <= N_BLOCKS) ? &mature_cbs[mb - 1] : nullptr;
            chain_blocks[off] = MineEmptyBlock(prev_hash, base_height + off, prev_time, nbits, beh_id, spend);
            prev_hash = chain_blocks[off].GetHash();
            prev_time = chain_blocks[off].nTime;
            if (mb >= 1 && mb <= N_BLOCKS) {
                blocks[mb] = chain_blocks[off];
            }
        }
        if (W_WINDOW < CORE_WINDOW && N_BLOCKS > W_WINDOW) {
            std::vector<CBlockHeader> hdrs;
            hdrs.reserve(CORE_WINDOW);
            for (int off = 1; off <= CORE_WINDOW; ++off) {
                hdrs.push_back(static_cast<const CBlockHeader&>(chain_blocks[off]));
            }
            BlockValidationState st;
            const CBlockIndex* plast = nullptr;
            (void)fx->m_node.chainman->ProcessNewBlockHeaders(hdrs, true, st, &plast);
            for (int off = W_WINDOW + 1; off <= CORE_WINDOW; ++off) {
                bool nb_out = false;
                fx->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(chain_blocks[off]), true, true, &nb_out);
            }
        }
    }

    CAddress RandAddr()
    {
        CAddress a;
        do {
            a = CAddress{CService{CNetAddr{in_addr{fx->m_rng.rand32()}}, 8333}, SERVICES};
        } while (!a.IsRoutable());
        return a;
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(m));
    }

    void Drain(CNode& n)
    {
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16; ++i) {
            n.fPauseSend = false;
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    void SendHeaders(CNode& n, int to_m)
    {
        if (to_m <= 0) return;
        int to_off = model_to_chain_off(to_m);
        std::vector<CBlock> hdrs;
        hdrs.reserve(to_off);
        for (int off = 1; off <= to_off; ++off) {
            CBlock hdr;
            static_cast<CBlockHeader&>(hdr) = static_cast<const CBlockHeader&>(chain_blocks[off]);
            hdrs.push_back(hdr);
        }
        Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        Drain(n);
    }

    void Begin()
    {
        End();
        size_t max_iters = (W_WINDOW < CORE_WINDOW) ? 16 : 128;
        if (chain_dirty && iters_in_fx >= max_iters) RecreateFx();
        if (chain_dirty) {
            ++iters_in_fx;
            MineFromTip();
            chain_dirty = false;
        }
        uint32_t tip_time = 0;
        {
            LOCK(cs_main);
            tip_time = fx->m_node.chainman->ActiveChain().Tip()->GetBlockTime();
        }
        NodeSeconds init_time{std::chrono::seconds{tip_time + 30 * 24 * 3600}};
        now = NodeSeconds{std::chrono::seconds{tip_time + (NEAR_TIP ? 600 : 30 * 24 * 3600)}};
        SetMockTime(NEAR_TIP ? init_time : now);
        if (fx->m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*fx->m_node.chainman).JumpOutOfIbd();
        }
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *fx->m_node.addrman, *fx->m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *fx->m_node.addrman, nullptr, *fx->m_node.chainman, *fx->m_node.mempool, *fx->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());

        for (const auto& [name, init_best] : g_peer_cfg) {
            CNodeOptions nopts{};
            if (MAX_CMPCT > 0 || MAX_REJECT > 0) {
                nopts.permission_flags = NetPermissionFlags::NoBan;
            }
            CNode* n = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "", ConnectionType::OUTBOUND_FULL_RELAY, false, 0, std::move(nopts)};
            peerman->InitializeNode(*n, SERVICES);
            connman->AddTestNode(*n);
            peers[name] = n;
            peer_ids[name] = n->GetId();
            last_best[name] = init_best;
            has_partial[name].clear();
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                peerman->SendMessages(*n);
            }
            Deliver(*n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                     int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                     uint64_t{0}, std::string{"/test/"}, int32_t{base_height}, true));
            Drain(*n);
            if (g_unready_peers.count(name) == 0) {
                Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
                Drain(*n);
                if (MAX_CMPCT > 0) {
                    Deliver(*n, NetMsg::Make(NetMsgType::SENDCMPCT, false, CMPCTBLOCKS_VERSION));
                    Drain(*n);
                    n->m_bip152_highbandwidth_to = true;
                }
                if (init_best > 0) {
                    SendHeaders(*n, init_best);
                }
            }
        }
        SetMockTime(now);
    }

    void End()
    {
        if (!connman && !peerman) return;
        if (fx && fx->m_node.validation_signals) {
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        for (auto& [_, n] : peers) {
            if (n) peerman->FinalizeNode(*n);
        }
        if (connman) connman->ClearTestNodes();
        peers.clear();
        peer_ids.clear();
        last_best.clear();
        has_partial.clear();
        peerman.reset();
        connman.reset();
        if (chain_dirty && fx && chain_blocks.size() > 1) {
            CBlockIndex* b1 = nullptr;
            {
                LOCK(cs_main);
                b1 = fx->m_node.chainman->m_blockman.LookupBlockIndex(chain_blocks[1].GetHash());
            }
            if (b1 && !(b1->nStatus & BLOCK_FAILED_VALID)) {
                BlockValidationState st;
                fx->m_node.chainman->ActiveChainstate().InvalidateBlock(st, b1);
                if (fx->m_node.validation_signals) {
                    fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
                }
            }
        }
    }

    ObsState Observe()
    {
        ObsState o;
        {
            LOCK(cs_main);
            for (int h = 1; h <= N_BLOCKS; ++h) {
                const CBlockIndex* idx = fx->m_node.chainman->m_blockman.LookupBlockIndex(blocks[h].GetHash());
                if (idx && (idx->nStatus & BLOCK_HAVE_DATA)) o.have.push_back(h);
            }
        }
        for (const auto& [name, _] : g_peer_cfg) {
            CNode* n = peers[name];
            PeerObs po;
            po.conn = (n != nullptr && !n->fDisconnect);
            po.ready = (po.conn && n->fSuccessfullyConnected);
            po.best = last_best[name];
            bool stalling = false;
            if (po.conn) {
                stalling = BdStalling(*peerman, n->GetId()).value_or(false);
                if (auto uh = BdUnknownBlock(*peerman, n->GetId()); uh && !uh->IsNull()) {
                    for (int m = 1; m <= N_BLOCKS; ++m) {
                        if (blocks[m].GetHash() == *uh) {
                            po.unk = m;
                            break;
                        }
                    }
                }
                CNodeStateStats stats;
                if (peerman->GetNodeStateStats(n->GetId(), stats)) {
                    int off = (stats.nSyncHeight < base_height) ? 0 : (stats.nSyncHeight - base_height);
                    int best_m = 0;
                    for (int m = 1; m <= N_BLOCKS; ++m) {
                        if (model_to_chain_off(m) <= off) best_m = m;
                    }
                    po.best = best_m;
                    last_best[name] = po.best;
                    for (int vh : stats.vHeightInFlight) {
                        int m = chain_off_to_model(vh - base_height);
                        po.q.push_back(m);
                        o.fl[m].push_back(name);
                    }
                }
            }
            o.peers[name] = std::move(po);
            o.stalling[name] = stalling;
        }
        for (auto& [_, ps] : o.fl) std::sort(ps.begin(), ps.end());
        return o;
    }

    void Disconnect(const std::string& p)
    {
        CNode* n = peers[p];
        if (!n) return;
        peerman->FinalizeNode(*n);
        n->fDisconnect = true;
        peers[p] = nullptr;
        has_partial[p].clear();
    }

    void DoRequest(const std::string& p)
    {
        CNode* n = peers[p];
        if (!n) return;
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
    }

    void DoBlock(const std::string& p, int b)
    {
        CNode* n = peers[p];
        if (!n) return;
        chain_dirty = true;
        Deliver(*n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(blocks[b])));
        Drain(*n);
        for (auto& [_, s] : has_partial) s.erase(b);
    }

    void DoReject(const std::string& p, int b)
    {
        CNode* n = peers[p];
        if (!n) return;
        CBlock mut = blocks[b];
        mut.vtx.push_back(mut.vtx.back());
        Deliver(*n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(mut)));
        Drain(*n);
        has_partial[p].erase(b);
    }

    void DoCmpct(const std::string& p, int b, int outcome)
    {
        CNode* n = peers[p];
        if (!n) return;
        bool had_p = has_partial[p].count(b) > 0;
        if (outcome == 1) {
            chain_dirty = true;
            if (had_p) {
                BlockTransactions txn;
                txn.blockhash = blocks[b].GetHash();
                txn.txn = {blocks[b].vtx[1]};
                Deliver(*n, NetMsg::Make(NetMsgType::BLOCKTXN, TX_WITH_WITNESS(txn)));
            } else {
                CmpctBuilder cmpct{blocks[b], 1};
                cmpct.Set({}, {{0, blocks[b].vtx[0]}, {0, blocks[b].vtx[1]}});
                Deliver(*n, NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
            }
            Drain(*n);
            for (auto& [_, s] : has_partial) s.erase(b);
        } else if (outcome == 2) {
            CBlockHeaderAndShortTxIDs cmpct{blocks[b], 1};
            Deliver(*n, NetMsg::Make(NetMsgType::CMPCTBLOCK, cmpct));
            Drain(*n);
            has_partial[p].insert(b);
        } else {
            if (had_p) {
                BlockTransactions txn;
                txn.blockhash = blocks[b].GetHash();
                Deliver(*n, NetMsg::Make(NetMsgType::BLOCKTXN, TX_WITH_WITNESS(txn)));
            } else {
                CmpctBuilder cmpct{blocks[b], 1};
                cmpct.Set({}, {});
                Deliver(*n, NetMsg::Make(NetMsgType::CMPCTBLOCK, static_cast<const CBlockHeaderAndShortTxIDs&>(cmpct)));
            }
            Drain(*n);
            has_partial[p].erase(b);
        }
    }

    void DoHeaders(const std::string& p, int b)
    {
        CNode* n = peers[p];
        if (!n) return;
        chain_dirty = true;
        SendHeaders(*n, b);
    }

    void DoInv(const std::string& p, int b)
    {
        CNode* n = peers[p];
        if (!n) return;
        std::vector<CInv> invs{CInv{MSG_BLOCK, blocks[b].GetHash()}};
        Deliver(*n, NetMsg::Make(NetMsgType::INV, invs));
        Drain(*n);
    }

    bool DoFetch(const std::string& p, int b)
    {
        NodeId nid = peer_ids.at(p);
        CNode* n = peers[p];
        size_t send_before = 0;
        if (n) {
            LOCK(n->cs_vSend);
            send_before = n->vSendMsg.size();
        }
        const CBlockIndex* idx = nullptr;
        {
            LOCK(cs_main);
            idx = fx->m_node.chainman->m_blockman.LookupBlockIndex(blocks[b].GetHash());
        }
        if (!idx) return false;
        bool ok = peerman->FetchBlock(nid, *idx).has_value();
        if (n) {
            LOCK(n->cs_vSend);
            if (!ok && n->vSendMsg.size() != send_before) std::abort();
        }
        return ok;
    }

    void DoCompleteHandshake(const std::string& p)
    {
        CNode* n = peers[p];
        if (!n) return;
        Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
        Drain(*n);
    }

    void DoStallTimeout(const std::string& p)
    {
        CNode* n = peers[p];
        if (!n) return;
        SetMockTime(now + std::chrono::seconds{70});
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
        if (n->fDisconnect) Disconnect(p);
        SetMockTime(now);
    }

    void DoDlTimeout(const std::string& p)
    {
        CNode* n = peers[p];
        if (!n) return;
        SetMockTime(now + (g_mut_nodltimeout ? std::chrono::seconds{1} : std::chrono::minutes{60}));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
        if (n->fDisconnect) Disconnect(p);
        SetMockTime(now);
    }
};

struct VarIdx {
    int have, fl, q, conn, stalling, best, unk, ready, act;
};

CoreHarness* g_core = nullptr;
VarIdx g_v;
std::array<uint64_t, MAX_STEPS + 2> g_depth_hist{};
uint64_t g_total_runs{0};
bool g_ran_bfs{false};

void cleanup_core()
{
    if (g_core) {
        g_core->End();
        delete g_core;
        g_core = nullptr;
    }
}

void dump_stats()
{
    if (g_ran_bfs || !env_flag("TLAC_STATS", false)) return;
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

ObsState extract_model(const tlac_v* vs)
{
    ObsState o;
    for (int64_t x : to_int_vec(vs[g_v.have])) o.have.push_back(static_cast<int>(x));
    std::sort(o.have.begin(), o.have.end());

    tlac_v v_fl = vs[g_v.fl];
    for (int h = 1; h <= N_BLOCKS; ++h) {
        tlac_v seq = 0;
        if (fcn_try_get_int(v_fl, h, &seq) && tlac_v_len(seq) > 0) {
            auto dst = to_str_vec(seq);
            std::sort(dst.begin(), dst.end());
            o.fl[h] = std::move(dst);
        }
    }

    for (const auto& [name, _] : g_peer_cfg) {
        PeerObs po;
        po.conn = fcn_str_bool(vs[g_v.conn], name.c_str());
        po.ready = fcn_str_bool(vs[g_v.ready], name.c_str());
        po.best = static_cast<int>(fcn_str_int(vs[g_v.best], name.c_str()));
        po.unk = static_cast<int>(fcn_str_int(vs[g_v.unk], name.c_str()));
        for (int64_t x : to_int_vec(fcn_get_str(vs[g_v.q], name))) po.q.push_back(static_cast<int>(x));
        o.peers[name] = std::move(po);
        o.stalling[name] = fcn_str_bool(vs[g_v.stalling], name.c_str());
    }
    o.act = rec_str(vs[g_v.act], "k");
    o.act_p = rec_str(vs[g_v.act], "p");
    o.act_b = static_cast<int>(rec_int(vs[g_v.act], "b"));
    o.act_o = rec_str(vs[g_v.act], "o");
    o.act_ok = rec_bool(vs[g_v.act], "ok");
    return o;
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(dump_stats);
    g_mut_nodltimeout = (env_str("BD_MUT") == "nodltimeout");
    g_peer_cfg = bd_peer_cfg();
    g_unready_peers = bd_unready_peers();
    init_model();
    g_v.have = var_index("have");
    g_v.fl = var_index("fl");
    g_v.q = var_index("q");
    g_v.conn = var_index("conn");
    g_v.stalling = var_index("stalling");
    g_v.best = var_index("best");
    g_v.unk = var_index("unk");
    g_v.ready = var_index("ready");
    g_v.act = var_index("act");
}

bool dispatch_step(const ObsState& s1, const ObsState& s2, const std::string& act)
{
    if ("Do" + s2.act != act && "Fuzz" + s2.act != act) {
        std::fprintf(stderr, "blockdownload action record %s does not name action %s\n", s2.act.c_str(), act.c_str());
        return false;
    }
    const std::string& p = s2.act_p;
    const int b = s2.act_b;
    if (!s1.peers.contains(p)) return false;
    if (s2.act == "Request") {
        g_core->DoRequest(p);
        return true;
    }
    if (s2.act == "Leave") {
        g_core->Disconnect(p);
        return true;
    }
    if (s2.act == "DlTimeout") {
        g_core->DoDlTimeout(p);
        return true;
    }
    if (s2.act == "StallTimeout") {
        g_core->DoStallTimeout(p);
        return true;
    }
    if (s2.act == "CompleteHandshake") {
        g_core->DoCompleteHandshake(p);
        return true;
    }
    if (b < 1 || b > N_BLOCKS) return false;
    if (s2.act == "Deliver" || s2.act == "Unsolicited") {
        g_core->DoBlock(p, b);
        return true;
    }
    if (s2.act == "Reject") {
        g_core->DoReject(p, b);
        return true;
    }
    if (s2.act == "Cmpct") {
        int outcome = s2.act_o == "got" ? 1 : s2.act_o == "hold" ? 2 : s2.act_o == "cancel" ? 3 : 0;
        if (outcome == 0) return false;
        g_core->DoCmpct(p, b, outcome);
        return true;
    }
    if (s2.act == "DirectFetch" || s2.act == "Announce") {
        g_core->DoHeaders(p, b);
        return true;
    }
    if (s2.act == "Inv") {
        g_core->DoInv(p, b);
        return true;
    }
    if (s2.act == "FetchBlock") {
        return g_core->DoFetch(p, b) == s2.act_ok;
    }
    return false;
}

int run_bfs_mode()
{
    g_ran_bfs = true;
    ObsState prev;
    auto on_reset = [&](size_t) -> bool {
        if (!g_core) g_core = new CoreHarness();
        g_core->Begin();
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        prev = extract_model(vs.data());
        ObsState c_obs = g_core->Observe();
        if (!c_obs.eq_core(prev)) return mismatch(false, "blockdownload init mismatch");
        return true;
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState next = extract_model(vs.data());
        if (!dispatch_step(prev, next, act)) {
            prev = std::move(next);
            return mismatch(false, "blockdownload dispatch failed step %zu (%s)", step_idx, act);
        }
        ObsState c_obs = g_core->Observe();
        if (!c_obs.eq_core(next)) {
            prev = std::move(next);
            return mismatch(false, "blockdownload mismatch step %zu (%s): have=%zu vs %zu fl=%zu vs %zu",
                            step_idx, act, c_obs.have.size(), prev.have.size(), c_obs.fl.size(), prev.fl.size());
        }
        prev = std::move(next);
        return true;
    };
    return run_bfs(on_reset, on_step, cleanup_core);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (!g_core) g_core = new CoreHarness();
    ObsState prev;
    size_t reached = 0;
    auto on_reset = [&](size_t) {
        g_core->Begin();
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        prev = extract_model(vs.data());
        if (!g_core->Observe().eq_core(prev)) mismatch(true, "blockdownload init mismatch");
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        std::array<tlac_v, 16> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        ObsState next = extract_model(vs.data());
        if (!dispatch_step(prev, next, act)) {
            mismatch(true, "unknown blockdownload action: %s", act);
        }
        ObsState c_obs = g_core->Observe();
        if (!c_obs.eq_core(next)) {
            mismatch(true, "blockdownload mismatch step %zu (%s): have=%zu vs %zu",
                     step_idx, act, c_obs.have.size(), next.have.size());
        }
        prev = std::move(next);
        reached = step_idx;
        return true;
    };
    run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
    g_core->End();
    ++g_total_runs;
    if (reached < g_depth_hist.size()) ++g_depth_hist[reached];
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
