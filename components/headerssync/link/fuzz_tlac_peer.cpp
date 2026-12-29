#include "../../../tools/fuzz_tlac_common.h"
#include "hs_cfg.h"
#include "fuzz_tlac_np.h"

#include <addrman.h>
#include <arith_uint256.h>
#include <chain.h>
#include <chainparams.h>
#include <common/args.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <net.h>
#include <net_processing.h>
#include <netgroup.h>
#include <netmessagemaker.h>
#include <node/block_template_manager.h>
#include <node/kernel_notifications.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <random.h>
#include <script/script.h>
#include <streams.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <util/check.h>
#include <util/time.h>
#include <validation.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <sstream>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"headerssync_peer_fuzz_tlac"};
};

namespace {

using namespace tlac_common;

constexpr int CFG_TIPH = HS_PEER_TIPH;
constexpr int CFG_SYNCED = HS_PEER_SYNCED;
constexpr int CFG_WMINH = HS_PEER_WMINH;
constexpr int CFG_NOUT = HS_PEER_NOUT;
constexpr size_t MAX_FUZZ_STEPS = 12;
constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};

struct CapturedMsg {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};
std::vector<CapturedMsg> g_sent;

struct Premined {
    std::vector<CBlock> main_blocks;
    std::vector<CBlock> fork_blocks;
    uint32_t gen_time{0};
    bool ready{false};

    void Ensure(int wmin_h)
    {
        if (ready && static_cast<int>(main_blocks.size()) > wmin_h) return;
        ArgsManager args;
        auto params = CreateChainParams(args, ChainType::REGTEST);
        const auto& consensus = params->GetConsensus();
        const CBlock& genesis = params->GenesisBlock();
        gen_time = genesis.nTime;

        main_blocks.clear();
        main_blocks.resize(wmin_h + 1);
        main_blocks[0] = genesis;
        uint256 prev_hash = genesis.GetHash();
        for (int h = 1; h <= wmin_h; ++h) {
            CBlock b;
            CMutableTransaction cb;
            cb.vin.resize(1);
            cb.vin[0].prevout.SetNull();
            cb.vin[0].scriptSig = CScript() << h << 1 << OP_0;
            cb.vout.resize(1);
            cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
            cb.vout[0].nValue = 50 * COIN;
            b.nVersion = 0x20000000;
            b.hashPrevBlock = prev_hash;
            b.nTime = gen_time + h * 10;
            b.nBits = genesis.nBits;
            b.nNonce = 0;
            b.vtx = {MakeTransactionRef(std::move(cb))};
            b.hashMerkleRoot = BlockMerkleRoot(b);
            while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) ++b.nNonce;
            main_blocks[h] = b;
            prev_hash = b.GetHash();
        }

        fork_blocks.clear();
        fork_blocks.resize(5);
        fork_blocks[0] = genesis;
        prev_hash = genesis.GetHash();
        for (int h = 1; h <= 4; ++h) {
            CBlock b;
            CMutableTransaction cb;
            cb.vin.resize(1);
            cb.vin[0].prevout.SetNull();
            cb.vin[0].scriptSig = CScript() << h << 2 << OP_0;
            cb.vout.resize(1);
            cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
            cb.vout[0].nValue = 50 * COIN;
            b.nVersion = 0x20000000;
            b.hashPrevBlock = prev_hash;
            b.nTime = gen_time + h * 10 + 1;
            b.nBits = genesis.nBits;
            b.nNonce = 0;
            b.vtx = {MakeTransactionRef(std::move(cb))};
            b.hashMerkleRoot = BlockMerkleRoot(b);
            while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) ++b.nNonce;
            fork_blocks[h] = b;
            prev_hash = b.GetHash();
        }
        ready = true;
    }
};

struct MinWorkSetup : ChainTestingSetup {
    MinWorkSetup(int wmin_h, const char* arg_to)
        : ChainTestingSetup{ChainType::REGTEST, TestOpts{.extra_args = {arg_to, "-nodebuglogfile"}, .setup_net = false}}
    {
        m_coins_db_in_memory = true;
        m_block_tree_db_in_memory = true;
        m_node.block_template_manager.reset();
        m_node.chainman.reset();
        ChainstateManager::Options chainman_opts{
            .chainparams = Params(),
            .datadir = m_args.GetDataDirNet(),
            .check_block_index = 1,
            .minimum_chain_work = arith_uint256{static_cast<uint64_t>(2 * (wmin_h + 1))},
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
        LoadVerifyActivateChainstate();
    }
};

struct Session {
    int tip_h{CFG_TIPH};
    int synced{CFG_SYNCED};
    int wmin_h{CFG_WMINH};
    int nout{CFG_NOUT};
    int64_t now_sec{0};
    int64_t init_now_sec{0};
    NodeId next_id{0};
    FastRandomContext rng{true};

    std::unique_ptr<MinWorkSetup> setup;
    std::unique_ptr<NetGroupManager> netgroupman;
    std::unique_ptr<AddrMan> addrman;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::vector<CNode*> out_peers;
    std::vector<int> out_sync_started;
    std::vector<int> out_armed;
    CNode* in_peer{nullptr};
    int in_sync_started{0};
    int in_armed{0};
    int64_t in_last_gh_sec{0};
    std::vector<uint256> last_in_locator;

    ~Session() { Stop(); }

    CAddress RandAddr()
    {
        CAddress a;
        do {
            a = CAddress{CService{CNetAddr{in_addr{rng.rand32()}}, 8333}, SERVICES};
        } while (!a.IsRoutable());
        return a;
    }

    void Stop()
    {
        if (setup && setup->m_node.validation_signals) {
            setup->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
        if (peerman) {
            for (CNode* n : out_peers) {
                if (n) peerman->FinalizeNode(*n);
            }
            if (in_peer) peerman->FinalizeNode(*in_peer);
        }
        if (connman) connman->ClearTestNodes();
        out_peers.clear();
        in_peer = nullptr;
        peerman.reset();
        connman.reset();
        addrman.reset();
        netgroupman.reset();
        if (setup) {
            setup->m_node.peerman.reset();
            setup.reset();
        }
    }

    void Start(Premined& pre)
    {
        init_pid_tmp("hs_peer");
        Stop();
        tip_h = CFG_TIPH;
        synced = CFG_SYNCED;
        wmin_h = CFG_WMINH;
        nout = CFG_NOUT;
        pre.Ensure(wmin_h);

        now_sec = synced
            ? static_cast<int64_t>(pre.gen_time) + tip_h * 10 + 60
            : static_cast<int64_t>(pre.gen_time) + wmin_h * 10 + 25 * 3600;
        SetMockTime(NodeSeconds{std::chrono::seconds{now_sec}});

        setup = std::make_unique<MinWorkSetup>(wmin_h, "-peertimeout=999999");
        SetMockTime(NodeSeconds{std::chrono::seconds{now_sec}});

        for (int h = 1; h <= tip_h; ++h) {
            auto blk = std::make_shared<const CBlock>(pre.main_blocks[h]);
            bool new_blk = false;
            setup->m_node.chainman->ProcessNewBlock(blk, true, true, &new_blk);
        }

        netgroupman = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
        addrman = std::make_unique<AddrMan>(*netgroupman, true, 0);
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *addrman, *netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        opts.max_headers_result = 2;
        opts.ignore_incoming_txs = true;
        peerman = PeerManager::make(*connman, *addrman, nullptr, *setup->m_node.chainman, *setup->m_node.mempool, *setup->m_node.warnings, opts);
        connman->SetMsgProc(peerman.get());

        auto add_peer = [&](ConnectionType ctype) -> CNode* {
            CNode* n = new CNode{++next_id, nullptr, RandAddr(), 0, 0, CAddress{}, "", ctype, false, 0};
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                connman->Handshake(*n, false, SERVICES, SERVICES, PROTOCOL_VERSION, true);
                (void)connman->ReceiveMsgFrom(*n, NetMsg::Make(NetMsgType::VERACK));
                n->fPauseSend = false;
                connman->ProcessMessagesOnce(*n);
                connman->FlushSendBuffer(*n);
            }
            connman->AddTestNode(*n);
            return n;
        };

        out_peers.resize(nout, nullptr);
        for (int i = 0; i < nout; ++i) {
            out_peers[i] = add_peer(ConnectionType::OUTBOUND_FULL_RELAY);
        }
        in_peer = add_peer(ConnectionType::INBOUND);
        init_now_sec = now_sec;
        out_sync_started.assign(nout, 0);
        out_armed.assign(nout, 0);
        in_sync_started = 0;
        in_armed = 0;
        in_last_gh_sec = 0;
        last_in_locator.clear();
        g_sent.clear();
        CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
        };
        connman->SetCaptureMessages(true);
    }

    bool CapturedGetHeadersFor(const CAddress& addr, std::vector<uint256>* loc_out)
    {
        bool found = false;
        for (const auto& m : g_sent) {
            if (m.addr == addr && m.type == NetMsgType::GETHEADERS) {
                found = true;
                if (loc_out) {
                    DataStream ds{m.data};
                    CBlockLocator loc;
                    uint256 stop;
                    ds >> loc >> stop;
                    *loc_out = loc.vHave;
                }
            }
        }
        return found;
    }

    bool HasQueuedGetHeaders(CNode& n)
    {
        LOCK(n.cs_vSend);
        const auto& [to_send, _more, msg_type] = n.m_transport->GetBytesToSend(false);
        if (!to_send.empty() && msg_type == NetMsgType::GETHEADERS) return true;
        for (const auto& m : n.vSendMsg) {
            if (m.m_type == NetMsgType::GETHEADERS) return true;
        }
        return false;
    }

    void RunSendMsgs(CNode*& slot, int out_idx)
    {
        if (!slot) return;
        CAddress addr = slot->addr;
        g_sent.clear();
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*slot);
            bool gh = HasQueuedGetHeaders(*slot);
            connman->FlushSendBuffer(*slot);
            if (CapturedGetHeadersFor(addr, nullptr)) gh = true;
            if (gh) {
                if (out_idx < 0) {
                    in_sync_started = 1;
                    if (!synced && now_sec == init_now_sec) in_armed = 1;
                    in_last_gh_sec = now_sec;
                } else {
                    out_sync_started[out_idx] = 1;
                    if (!synced && now_sec == init_now_sec) out_armed[out_idx] = 1;
                }
            }
        }
        g_sent.clear();
        if (slot->fDisconnect) {
            if (out_idx < 0) {
                in_sync_started = 0;
                in_armed = 0;
                last_in_locator.clear();
            } else {
                out_sync_started[out_idx] = 0;
                out_armed[out_idx] = 0;
            }
            peerman->FinalizeNode(*slot);
            slot = nullptr;
        }
    }

    void SendHeaders(const std::vector<CBlock>& chain, int s)
    {
        if (!in_peer) return;
        CAddress addr = in_peer->addr;
        g_sent.clear();
        std::vector<CBlock> hdrs;
        for (int h = s + 1; h <= s + 2; ++h) {
            CBlock hdr;
            static_cast<CBlockHeader&>(hdr) = static_cast<const CBlockHeader&>(chain[h]);
            hdrs.push_back(hdr);
        }
        connman->FlushSendBuffer(*in_peer);
        (void)connman->ReceiveMsgFrom(*in_peer, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 8; ++i) {
                in_peer->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*in_peer)) break;
            }
            connman->FlushSendBuffer(*in_peer);
        }
        std::vector<uint256> loc;
        if (CapturedGetHeadersFor(addr, &loc)) {
            in_last_gh_sec = now_sec;
            last_in_locator = std::move(loc);
        }
        g_sent.clear();
        if (in_peer->fDisconnect) {
            in_sync_started = 0;
            in_armed = 0;
            last_in_locator.clear();
            peerman->FinalizeNode(*in_peer);
            in_peer = nullptr;
        }
    }

    void SendEmptyHeaders()
    {
        if (!in_peer) return;
        g_sent.clear();
        std::vector<CBlock> hdrs;
        connman->FlushSendBuffer(*in_peer);
        (void)connman->ReceiveMsgFrom(*in_peer, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 8; ++i) {
                in_peer->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*in_peer)) break;
            }
            connman->FlushSendBuffer(*in_peer);
        }
        g_sent.clear();
        in_last_gh_sec = 0;
        last_in_locator.clear();
        if (in_peer->fDisconnect) {
            in_sync_started = 0;
            in_armed = 0;
            peerman->FinalizeNode(*in_peer);
            in_peer = nullptr;
        }
    }

    void SendOutTipHeader(int out_idx, const std::vector<CBlock>& chain, int h)
    {
        CNode*& slot = out_peers[out_idx];
        if (!slot) return;
        g_sent.clear();
        std::vector<CBlock> hdrs;
        CBlock hdr;
        static_cast<CBlockHeader&>(hdr) = static_cast<const CBlockHeader&>(chain[h]);
        hdrs.push_back(hdr);
        connman->FlushSendBuffer(*slot);
        (void)connman->ReceiveMsgFrom(*slot, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            for (int i = 0; i < 8; ++i) {
                slot->fPauseSend = false;
                if (!connman->ProcessMessagesOnce(*slot)) break;
            }
            connman->FlushSendBuffer(*slot);
        }
        g_sent.clear();
        if (slot->fDisconnect) {
            out_sync_started[out_idx] = 0;
            out_armed[out_idx] = 0;
            peerman->FinalizeNode(*slot);
            slot = nullptr;
        }
    }

    void Tick()
    {
        now_sec += 17 * 60;
        SetMockTime(NodeSeconds{std::chrono::seconds{now_sec}});
    }

    int LookupHeight(const std::vector<CBlock>& chain, const uint256& hash) const
    {
        for (size_t h = 0; h < chain.size(); ++h) {
            if (chain[h].GetHash() == hash) return static_cast<int>(h);
        }
        return -1;
    }
};

struct VarIdx {
    int time{-1}, bestH{-1}, outSync{-1}, outArmed{-1}, outDisc{-1}, outProt{-1}, nSync{-1};
    int inSync{-1}, inArmed{-1}, inDisc{-1}, inRecentGH{-1};
    int inHsPhase{-1}, inHsBranch{-1}, inHsStart{-1}, inHsH{-1}, inRedlH{-1};
    int forkStored{-1}, ev{-1};
};
VarIdx g_v;

void init_model_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    init_model();
    g_v.time = var_index("time");
    g_v.bestH = var_index("bestH");
    g_v.outSync = var_index("outSync");
    g_v.outArmed = var_index("outArmed");
    g_v.outDisc = var_index("outDisc");
    g_v.outProt = var_index("outProt");
    g_v.nSync = var_index("nSync");
    g_v.inSync = var_index("inSync");
    g_v.inArmed = var_index("inArmed");
    g_v.inDisc = var_index("inDisc");
    g_v.inRecentGH = var_index("inRecentGH");
    g_v.inHsPhase = var_index("inHsPhase");
    g_v.inHsBranch = var_index("inHsBranch");
    g_v.inHsStart = var_index("inHsStart");
    g_v.inHsH = var_index("inHsH");
    g_v.inRedlH = var_index("inRedlH");
    g_v.forkStored = var_index("forkStored");
    g_v.ev = var_index("ev");
}

std::string compare_state(const Session& sess, const Premined& pre, const tlac_v* vs)
{
    int best_h = 0;
    int fork_stored = 0;
    {
        LOCK(cs_main);
        if (sess.setup->m_node.chainman->m_best_header) {
            best_h = sess.setup->m_node.chainman->m_best_header->nHeight;
        }
        for (int h = 1; h <= 4; ++h) {
            if (sess.setup->m_node.chainman->m_blockman.LookupBlockIndex(pre.fork_blocks[h].GetHash()) != nullptr) {
                fork_stored = 1;
                break;
            }
        }
    }
    int in_disc = (sess.in_peer == nullptr || sess.in_peer->fDisconnect) ? 1 : 0;
    int64_t presync_h = -1;
    if (!in_disc) {
        CNodeStateStats stats;
        if (sess.peerman->GetNodeStateStats(sess.in_peer->GetId(), stats)) {
            presync_h = stats.presync_height;
        }
    }
    std::string in_hs_phase = "NONE";
    std::string in_hs_branch = "H";
    int in_hs_start = 0;
    int in_redl_h = 0;
    if (!in_disc && presync_h >= 0 && !sess.last_in_locator.empty()) {
        if (sess.last_in_locator.size() >= 2) {
            int sh = sess.LookupHeight(pre.main_blocks, sess.last_in_locator[1]);
            if (sh >= 0) in_hs_start = sh;
        }
        int fh = sess.LookupHeight(pre.fork_blocks, sess.last_in_locator[0]);
        if (fh >= 1) {
            in_hs_phase = "PRE";
            in_hs_branch = "F";
        } else {
            int mh = sess.LookupHeight(pre.main_blocks, sess.last_in_locator[0]);
            if (mh >= 0 && mh < presync_h) {
                in_hs_phase = "RE";
                in_hs_branch = "H";
                in_redl_h = mh;
            } else {
                in_hs_phase = "PRE";
                in_hs_branch = "H";
            }
        }
    }
    int tm = (sess.now_sec > sess.init_now_sec) ? 1 : 0;
    int in_sync_v = in_disc ? 0 : sess.in_sync_started;
    int in_arm_v = in_disc ? 0 : sess.in_armed;
    int in_recent_gh = (sess.in_last_gh_sec > 0 && (sess.now_sec - sess.in_last_gh_sec) <= 120) ? 1 : 0;
    int n_sync = in_sync_v;
    std::array<int, 2> os_v{}, oa_v{}, od_v{}, op_v{};
    for (int i = 0; i < sess.nout; ++i) {
        od_v[i] = (sess.out_peers[i] == nullptr || sess.out_peers[i]->fDisconnect) ? 1 : 0;
        os_v[i] = od_v[i] ? 0 : sess.out_sync_started[i];
        oa_v[i] = od_v[i] ? 0 : sess.out_armed[i];
        op_v[i] = (!od_v[i] && HsOutProtected(*sess.peerman, sess.out_peers[i]->GetId())) ? 1 : 0;
        n_sync += os_v[i];
    }

    std::ostringstream err;
    if (tm != as_int(vs[g_v.time])) err << " time(" << tm << "!=" << as_int(vs[g_v.time]) << ")";
    if (best_h != as_int(vs[g_v.bestH])) err << " bestH(" << best_h << "!=" << as_int(vs[g_v.bestH]) << ")";
    if (fork_stored != (as_bool(vs[g_v.forkStored]) ? 1 : 0)) err << " forkStored";
    if (n_sync != as_int(vs[g_v.nSync])) err << " nSync(" << n_sync << "!=" << as_int(vs[g_v.nSync]) << ")";
    if (in_sync_v != (as_bool(vs[g_v.inSync]) ? 1 : 0)) err << " inSync";
    if (in_arm_v != (as_bool(vs[g_v.inArmed]) ? 1 : 0)) err << " inArmed";
    if (in_disc != (as_bool(vs[g_v.inDisc]) ? 1 : 0)) err << " inDisc";
    if (in_recent_gh != (as_bool(vs[g_v.inRecentGH]) ? 1 : 0)) err << " inRecentGH(" << in_recent_gh << ")";
    if (in_hs_phase != as_cstr(vs[g_v.inHsPhase])) err << " inHsPhase(" << in_hs_phase << "!=" << as_cstr(vs[g_v.inHsPhase]) << ")";
    if (in_hs_branch != as_cstr(vs[g_v.inHsBranch])) err << " inHsBranch";
    if (in_hs_start != as_int(vs[g_v.inHsStart])) err << " inHsStart";
    if (presync_h != as_int(vs[g_v.inHsH])) err << " inHsH(" << presync_h << "!=" << as_int(vs[g_v.inHsH]) << ")";
    if (in_redl_h != as_int(vs[g_v.inRedlH])) err << " inRedlH";
    for (int i = 0; i < sess.nout; ++i) {
        if (os_v[i] != (fcn_bool_at(vs[g_v.outSync], i + 1) ? 1 : 0)) err << " outSync[" << (i + 1) << "]";
        if (oa_v[i] != (fcn_bool_at(vs[g_v.outArmed], i + 1) ? 1 : 0)) err << " outArmed[" << (i + 1) << "]";
        if (od_v[i] != (fcn_bool_at(vs[g_v.outDisc], i + 1) ? 1 : 0)) err << " outDisc[" << (i + 1) << "]";
        if (op_v[i] != (fcn_bool_at(vs[g_v.outProt], i + 1) ? 1 : 0)) err << " outProt[" << (i + 1) << "]";
    }
    return err.str();
}

void apply_ev(Session& sess, const Premined& pre, tlac_v ev)
{
    std::string a = rec_str(ev, "a");
    if (a == "sm_out") {
        int p = static_cast<int>(rec_int(ev, "p"));
        sess.RunSendMsgs(sess.out_peers[p - 1], p - 1);
    } else if (a == "sm_in") {
        sess.RunSendMsgs(sess.in_peer, -1);
    } else if (a == "hdr_h") {
        int s = static_cast<int>(rec_int(ev, "s"));
        sess.SendHeaders(pre.main_blocks, s);
    } else if (a == "hdr_f") {
        int s = static_cast<int>(rec_int(ev, "s"));
        sess.SendHeaders(pre.fork_blocks, s);
    } else if (a == "hdr_empty") {
        sess.SendEmptyHeaders();
    } else if (a == "hdr_out_tip") {
        int p = static_cast<int>(rec_int(ev, "p"));
        int s = static_cast<int>(rec_int(ev, "s"));
        sess.SendOutTipHeader(p - 1, pre.main_blocks, s);
    } else if (a == "tick") {
        sess.Tick();
    } else {
        std::abort();
    }
}

int run_bfs_mode()
{
    ::setenv("TLAC_BFS_ALL_EDGES", "1", 0);
    Premined pre;
    Session sess;
    size_t err_printed = 0;
    auto on_reset = [&](size_t) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        sess.Start(pre);
        std::string err = compare_state(sess, pre, vs.data());
        if (!err.empty()) {
            if (++err_printed <= 3) return mismatch(false, "headerssync_peer init mismatch:%s", err.c_str());
            return false;
        }
        return true;
    };
    auto on_step = [&](const char* act_name, size_t) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        apply_ev(sess, pre, vs[g_v.ev]);
        std::string err = compare_state(sess, pre, vs.data());
        if (!err.empty()) {
            if (++err_printed <= 3) return mismatch(false, "headerssync_peer mismatch on %s:%s", act_name ? act_name : "?", err.c_str());
            return false;
        }
        return true;
    };
    auto on_cleanup = [&]() {
        sess.Stop();
        cleanup_pid_tmp();
    };
    return run_bfs(on_reset, on_step, on_cleanup);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 1) return 0;
    static Premined pre;
    static Session sess;
    auto on_reset = [&](size_t) {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        sess.Start(pre);
        std::string err = compare_state(sess, pre, vs.data());
        if (!err.empty()) mismatch(true, "headerssync_peer fuzz init mismatch:%s", err.c_str());
    };
    auto on_step = [&](const char*, size_t) -> bool {
        std::array<tlac_v, 32> vs{};
        read_cur_vars(vs.data(), static_cast<int>(vs.size()));
        apply_ev(sess, pre, vs[g_v.ev]);
        std::string err = compare_state(sess, pre, vs.data());
        if (!err.empty()) mismatch(true, "headerssync_peer fuzz mismatch:%s", err.c_str());
        return true;
    };
    run_fuzz_trace(data, size, MAX_FUZZ_STEPS, true, on_reset, on_step);
    sess.Stop();
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_one)
