#include "../../../tools/fuzz_tlac_common.h"
#include "fuzz_tlac_np.h"
#include "outbound_cfg.h"

#include <addrman.h>
#include <arpa/inet.h>
#include <chain.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <consensus/merkle.h>
#include <logging.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/connection_types.h>
#include <node/protocol_version.h>
#include <pow.h>
#include <primitives/block.h>
#include <protocol.h>
#include <script/script.h>
#include <streams.h>
#include <sync.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>
#include <validation.h>
#include <validationinterface.h>

#include <algorithm>
#include <functional>
#include <list>
#include <memory>
#include <mutex>
#include <tuple>
#include <util/fs.h>

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"outbound_fuzz_tlac"};
};

namespace {

using namespace std::chrono_literals;
using namespace tlac_common;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr int MAX_PROTECT_REAL = 4;
constexpr int MAX_PROTECT_CFG = OUT_MAX_PROTECT;
constexpr int MAX_WORK_CFG = OUT_MAX_WORK;
constexpr size_t MAX_STEPS = 120;

struct VarIdx {
    int st{-1};
    int best{-1};
    int sync{-1};
    int ts{-1};
    int wh{-1};
    int sg{-1};
    int prot{-1};
    int nprot{-1};
    int tip{-1};
};

struct ModelState {
    std::map<std::string, std::string> st;
    std::map<std::string, int64_t> best;
    std::map<std::string, bool> sync;
    std::map<std::string, std::string> ts;
    std::map<std::string, int64_t> wh;
    std::map<std::string, bool> sg;
    std::map<std::string, bool> prot;
    int nprot{0};
    int tip{0};
};

VarIdx g_v;
std::map<std::string, std::string> g_kind;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    g_kind = out_peer_kinds();
    init_model();
    g_v.st = var_index("st");
    g_v.best = var_index("best");
    g_v.sync = var_index("sync");
    g_v.ts = var_index("ts");
    g_v.wh = var_index("wh");
    g_v.sg = var_index("sg");
    g_v.prot = var_index("prot");
    g_v.nprot = var_index("nprot");
    g_v.tip = var_index("tip");
}

ModelState read_model_state()
{
    ModelState ms;
    ms.st = to_str_str_map(cur_var(g_v.st));
    ms.best = to_str_int_map(cur_var(g_v.best));
    ms.sync = to_str_bool_map(cur_var(g_v.sync));
    ms.ts = to_str_str_map(cur_var(g_v.ts));
    ms.wh = to_str_int_map(cur_var(g_v.wh));
    ms.sg = to_str_bool_map(cur_var(g_v.sg));
    ms.prot = to_str_bool_map(cur_var(g_v.prot));
    ms.nprot = as_i32(cur_var(g_v.nprot));
    ms.tip = as_i32(cur_var(g_v.tip));
    return ms;
}

struct CoreHarness {
    std::unique_ptr<TestingSetup> fx;
    int base_height{0};
    int beh_id{0};
    size_t iters_in_fx{0};
    std::vector<CBlock> blocks;
    CBlockHeader base_hdr;
    std::unique_ptr<ConnmanTestMsg> connman;
    std::unique_ptr<PeerManager> peerman;
    std::vector<CNode*> fillers;
    std::map<std::string, CNode*> peers;
    std::map<std::string, int> last_hdr;
    NodeId next_id{0};
    NodeSeconds now{};
    uint32_t addr_seq{1};

    std::mutex log_mtx;
    std::vector<std::string> logs;
    std::vector<std::tuple<CAddress, std::string, std::vector<unsigned char>>> sent;
    std::list<std::function<void(const std::string&)>>::iterator log_it;
    bool log_reg{false};

    CoreHarness()
    {
        init_pid_tmp("out_tmp");
        RecreateFx();
    }

    ~CoreHarness()
    {
        End();
        if (log_reg) {
            LogInstance().DeleteCallback(log_it);
            log_reg = false;
        }
        CaptureMessage = [](const CAddress&, const std::string&, std::span<const unsigned char>, bool) {};
        fx.reset();
        cleanup_pid_tmp();
    }

    void EnsureLog()
    {
        if (log_reg) return;
        LogInstance().EnableCategory(BCLog::NET);
        LogInstance().SetLogLevel(BCLog::Level::Debug);
        log_it = LogInstance().PushBackCallback([this](const std::string& s) {
            std::lock_guard<std::mutex> lk(log_mtx);
            logs.push_back(s);
        });
        log_reg = true;
    }

    void ClearLogs()
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        logs.clear();
        sent.clear();
    }

    bool LogHas(const std::string& needle)
    {
        std::lock_guard<std::mutex> lk(log_mtx);
        for (const auto& s : logs) {
            if (s.find(needle) != std::string::npos) return true;
        }
        return false;
    }

    CBlock MineOne(const uint256& prev_hash, int h, uint32_t prev_time, uint32_t nbits, int tag)
    {
        const auto& consensus = Params().GetConsensus();
        CBlock b;
        CMutableTransaction cb;
        cb.vin.resize(1);
        cb.vin[0].prevout.SetNull();
        cb.vin[0].scriptSig = CScript() << h << tag << OP_0;
        cb.vout.resize(1);
        cb.vout[0].scriptPubKey = CScript() << OP_TRUE;
        cb.vout[0].nValue = GetBlockSubsidy(h, consensus);
        b.nVersion = 0x20000000;
        b.hashPrevBlock = prev_hash;
        b.nTime = prev_time + 1;
        b.nBits = nbits;
        b.nNonce = 0;
        b.vtx = {MakeTransactionRef(std::move(cb))};
        b.hashMerkleRoot = BlockMerkleRoot(b);
        while (!CheckProofOfWork(b.GetHash(), b.nBits, consensus)) ++b.nNonce;
        return b;
    }

    void RecreateFx()
    {
        End();
        if (log_reg) {
            LogInstance().DeleteCallback(log_it);
            log_reg = false;
        }
        if (fx) {
            if (fx->m_node.validation_signals) {
                fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            }
            fx->m_node.peerman.reset();
        }
        fx.reset();
        TestOpts o;
        o.extra_args = {"-nodebuglogfile"};
        fx = std::make_unique<TestingSetup>(ChainType::REGTEST, o);
        EnsureLog();
        iters_in_fx = 0;
        beh_id = 0;
        next_id = 0;
        addr_seq = 1;
        for (int i = 0; i < 2; ++i) {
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
            CBlock b = MineOne(ph, h, pt, nb, 0);
            bool new_blk = false;
            fx->m_node.chainman->ProcessNewBlock(std::make_shared<const CBlock>(b), true, true, &new_blk);
        }
    }

    void MineFromTip()
    {
        blocks.clear();
        blocks.resize(MAX_WORK_CFG + 1);
        uint256 prev_hash;
        uint32_t prev_time = 0, nbits = 0;
        {
            LOCK(cs_main);
            const CBlockIndex* tip = fx->m_node.chainman->ActiveChain().Tip();
            base_height = tip->nHeight;
            base_hdr = tip->GetBlockHeader();
            prev_hash = tip->GetBlockHash();
            prev_time = tip->GetBlockTime();
            nbits = tip->nBits;
        }
        ++beh_id;
        for (int w = 1; w <= MAX_WORK_CFG; ++w) {
            blocks[w] = MineOne(prev_hash, base_height + w, prev_time, nbits, beh_id);
            prev_hash = blocks[w].GetHash();
            prev_time = blocks[w].nTime;
        }
    }

    CAddress NextAddr()
    {
        uint32_t k = addr_seq++;
        in_addr ia{};
        ia.s_addr = htonl((1u << 24) | ((1u + (k >> 8)) << 16) | (1u + (k & 0xffu)));
        return CAddress{CService{CNetAddr{ia}, 8333}, SERVICES};
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        connman->FlushSendBuffer(n);
        (void)connman->ReceiveMsgFrom(n, std::move(m));
        LOCK(NetEventsInterface::g_msgproc_mutex);
        for (int i = 0; i < 16 && !n.fDisconnect; ++i) {
            if (!connman->ProcessMessagesOnce(n)) break;
        }
    }

    void AnswerPings(CNode& n)
    {
        std::vector<uint64_t> nonces;
        {
            std::lock_guard<std::mutex> lk(log_mtx);
            for (const auto& [addr, type, data] : sent) {
                if (addr == n.addr && type == NetMsgType::PING) {
                    uint64_t nonce = 0;
                    DataStream{data} >> nonce;
                    nonces.push_back(nonce);
                }
            }
            std::erase_if(sent, [&](const auto& t) { return std::get<0>(t) == n.addr; });
        }
        connman->FlushSendBuffer(n);
        for (uint64_t nonce : nonces) {
            if (n.fDisconnect) break;
            Deliver(n, NetMsg::Make(NetMsgType::PONG, nonce));
        }
    }

    CNode* ConnectNode(ConnectionType ct, bool relay)
    {
        CNode* n = new CNode{++next_id, nullptr, NextAddr(), 0, 0, CAddress{}, "", ct, false, 0};
        peerman->InitializeNode(*n, SERVICES);
        connman->AddTestNode(*n);
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            peerman->SendMessages(*n);
        }
        Deliver(*n, NetMsg::Make(NetMsgType::VERSION, PROTOCOL_VERSION, Using<CustomUintFormatter<8>>(SERVICES),
                                 int64_t{0}, int64_t{0}, CNetAddr::V1(CService{}), int64_t{0},
                                 CNetAddr::V1(CService{}), uint64_t{fx->m_rng.rand64() | 1},
                                 std::string{"/test/"}, int32_t{base_height}, relay));
        Deliver(*n, NetMsg::Make(NetMsgType::VERACK));
        AnswerPings(*n);
        return n;
    }

    void SendHeaderRange(CNode& n, int from_w, int to_w)
    {
        std::vector<CBlock> hdrs;
        for (int w = from_w; w <= to_w; ++w) {
            CBlock h;
            static_cast<CBlockHeader&>(h) = (w == 0) ? base_hdr : static_cast<const CBlockHeader&>(blocks[w]);
            hdrs.push_back(h);
        }
        Deliver(n, NetMsg::Make(NetMsgType::HEADERS, TX_WITH_WITNESS(hdrs)));
        AnswerPings(n);
    }

    void Begin()
    {
        End();
        if (iters_in_fx >= 128) RecreateFx();
        ++iters_in_fx;
        MineFromTip();
        uint32_t tip_time = 0;
        {
            LOCK(cs_main);
            tip_time = fx->m_node.chainman->ActiveChain().Tip()->GetBlockTime();
        }
        now = NodeSeconds{std::chrono::seconds{tip_time + 12060}};
        SetMockTime(now);
        if (fx->m_node.chainman->IsInitialBlockDownload()) {
            static_cast<TestChainstateManager&>(*fx->m_node.chainman).JumpOutOfIbd();
        }
        connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *fx->m_node.addrman, *fx->m_node.netgroupman, Params());
        PeerManager::Options opts;
        opts.deterministic_rng = true;
        peerman = PeerManager::make(*connman, *fx->m_node.addrman, nullptr, *fx->m_node.chainman, *fx->m_node.mempool, *fx->m_node.warnings, opts);
        CConnman::Options conn_opts;
        conn_opts.m_msgproc = peerman.get();
        conn_opts.nSendBufferMaxSize = DEFAULT_MAXSENDBUFFER * 1000;
        conn_opts.nReceiveFloodSize = DEFAULT_MAXRECEIVEBUFFER * 1000;
        connman->Init(conn_opts);
        connman->SetCaptureMessages(true);
        CaptureMessage = [this](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
            if (!in) {
                std::lock_guard<std::mutex> lk(log_mtx);
                sent.emplace_back(addr, type, std::vector<unsigned char>(data.begin(), data.end()));
            }
        };
        if (fx->m_node.validation_signals) {
            fx->m_node.validation_signals->RegisterValidationInterface(peerman.get());
        }
        int n_fillers = std::max(0, MAX_PROTECT_REAL - MAX_PROTECT_CFG);
        for (int i = 0; i < n_fillers; ++i) {
            CNode* f = ConnectNode(ConnectionType::OUTBOUND_FULL_RELAY, true);
            SendHeaderRange(*f, 0, 0);
            fillers.push_back(f);
        }
        ClearLogs();
    }

    void End()
    {
        if (!connman && !peerman) return;
        if (fx && fx->m_node.validation_signals) {
            fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
            fx->m_node.validation_signals->UnregisterValidationInterface(peerman.get());
        }
        for (auto& [_, n] : peers) {
            if (n) peerman->FinalizeNode(*n);
        }
        for (auto* f : fillers) {
            if (f) peerman->FinalizeNode(*f);
        }
        if (connman) connman->ClearTestNodes();
        peers.clear();
        fillers.clear();
        last_hdr.clear();
        peerman.reset();
        connman.reset();
        ClearLogs();
    }

    int TipOffset() const
    {
        LOCK(cs_main);
        return fx->m_node.chainman->ActiveChain().Height() - base_height;
    }
};

struct Session : BfsStats {
    std::unique_ptr<CoreHarness> hp;
    ModelState prev;
    bool abort_on_mismatch{true};
    CoreHarness& h()
    {
        if (!hp) hp = std::make_unique<CoreHarness>();
        return *hp;
    }
};

bool report_mismatch(Session& s, const char* act, const std::string& msg)
{
    if (s.mismatches < 5) {
        return mismatch(s.abort_on_mismatch, "outbound mismatch (%s): %s", act, msg.c_str());
    }
    if (s.abort_on_mismatch) std::abort();
    return false;
}

bool check_state(Session& s, const ModelState& cur, const char* act)
{
    int ctip = s.h().TipOffset();
    if (ctip != cur.tip) {
        return report_mismatch(s, act, "tip model=" + std::to_string(cur.tip) + " core=" + std::to_string(ctip));
    }
    int cnprot = ProtectedOutboundCount(*s.h().peerman) - static_cast<int>(s.h().fillers.size());
    if (cnprot != cur.nprot) {
        return report_mismatch(s, act, "nprot model=" + std::to_string(cur.nprot) + " core=" + std::to_string(cnprot));
    }
    for (const auto& [p, _] : g_kind) {
        const std::string& mst = cur.st.at(p);
        bool mprot = cur.prot.at(p);
        auto it = s.h().peers.find(p);
        if (mst != "conn" && mst != "marked") {
            if (mprot) {
                return report_mismatch(s, act, "prot[" + p + "] model=1 without a live node");
            }
            continue;
        }
        if (it == s.h().peers.end() || !it->second) {
            return report_mismatch(s, act, "missing live node for " + p);
        }
        ChainSyncView cs = ChainSyncState(*s.h().peerman, it->second->GetId());
        if (!cs.found) {
            return report_mismatch(s, act, "no chain sync state for " + p);
        }
        if (cs.protect != mprot) {
            return report_mismatch(s, act, "prot[" + p + "] model=" + std::to_string(mprot) + " core=" + std::to_string(cs.protect));
        }
        std::string cts = cs.timeout == 0s ? "off" : (GetTime<std::chrono::seconds>() > cs.timeout ? "expired" : "armed");
        if (cts != cur.ts.at(p)) {
            return report_mismatch(s, act, "ts[" + p + "] model=" + cur.ts.at(p) + " core=" + cts);
        }
        int64_t cwh = cs.work_height < 0 ? 0 : cs.work_height - s.h().base_height;
        if (cwh != cur.wh.at(p)) {
            return report_mismatch(s, act, "wh[" + p + "] model=" + std::to_string(cur.wh.at(p)) + " core=" + std::to_string(cwh));
        }
        if (cs.sent_getheaders != cur.sg.at(p)) {
            return report_mismatch(s, act, "sg[" + p + "] model=" + std::to_string(cur.sg.at(p)) + " core=" + std::to_string(cs.sent_getheaders));
        }
        bool cdisc = it->second->fDisconnect.load();
        bool mdisc = (mst == "marked");
        if (cdisc != mdisc) {
            return report_mismatch(s, act, "fDisconnect[" + p + "] model=" + std::to_string(mdisc) + " core=" + std::to_string(cdisc));
        }
        CNodeStateStats stats;
        if (!s.h().peerman->GetNodeStateStats(it->second->GetId(), stats)) {
            return report_mismatch(s, act, "no node state for " + p);
        }
        int64_t cbest = stats.nSyncHeight < 0 ? -1 : stats.nSyncHeight - s.h().base_height;
        if (cbest != cur.best.at(p)) {
            return report_mismatch(s, act, "best[" + p + "] model=" + std::to_string(cur.best.at(p)) + " core=" + std::to_string(cbest));
        }
    }
    return true;
}

bool reset_session(Session& s)
{
    s.h().Begin();
    for (const auto& [p, _] : g_kind) {
        s.h().last_hdr[p] = -1;
    }
    s.prev = read_model_state();
    return check_state(s, s.prev, "Init");
}

bool apply_step(Session& s, const char* act_name)
{
    ModelState cur = read_model_state();
    std::string act = act_name ? act_name : "";

    if (act.rfind("Connect_", 0) == 0) {
        std::string p = act.substr(8);
        bool is_full = (g_kind.at(p) == "full");
        s.h().ClearLogs();
        CNode* n = s.h().ConnectNode(is_full ? ConnectionType::OUTBOUND_FULL_RELAY : ConnectionType::BLOCK_RELAY, is_full);
        s.h().peers[p] = n;
        s.h().last_hdr[p] = -1;
    } else if (act.rfind("Headers_", 0) == 0) {
        std::string p = act.substr(8);
        CNode* n = s.h().peers.at(p);
        int w = static_cast<int>(cur.best.at(p));
        int prev_w = s.h().last_hdr[p];
        int from_w = (prev_w < 0) ? 0 : (prev_w < w ? prev_w + 1 : w);
        s.h().ClearLogs();
        s.h().SendHeaderRange(*n, from_w, w);
        s.h().last_hdr[p] = std::max(prev_w, w);
    } else if (act.rfind("Deliver_", 0) == 0) {
        std::string p = act.substr(8);
        CNode* n = s.h().peers.at(p);
        s.h().ClearLogs();
        s.h().Deliver(*n, NetMsg::Make(NetMsgType::BLOCK, TX_WITH_WITNESS(s.h().blocks[cur.tip])));
        s.h().AnswerPings(*n);
        if (s.h().fx->m_node.validation_signals) {
            s.h().fx->m_node.validation_signals->SyncWithValidationInterfaceQueue();
        }
    } else if (act == "Expire") {
        s.h().now = NodeSeconds{s.h().now.time_since_epoch() + 1201s};
        SetMockTime(s.h().now);
    } else if (act.rfind("Consider_", 0) == 0) {
        std::string p = act.substr(9);
        CNode* n = s.h().peers.at(p);
        s.h().ClearLogs();
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            s.h().peerman->SendMessages(*n);
        }
        s.h().AnswerPings(*n);
        std::string gh_needle = "sending getheaders to outbound peer=" + std::to_string(n->GetId()) + " to verify chain work";
        bool core_sent_gh = s.h().LogHas(gh_needle);
        bool model_sent_gh = (!s.prev.sg.at(p) && cur.sg.at(p));
        if (core_sent_gh != model_sent_gh) {
            s.prev = std::move(cur);
            return report_mismatch(s, act_name, "getheaders[" + p + "] model=" + std::to_string(model_sent_gh) + " core=" + std::to_string(core_sent_gh));
        }
    } else if (act.rfind("RemovePeer_", 0) == 0) {
        std::string p = act.substr(11);
        auto it = s.h().peers.find(p);
        if (it != s.h().peers.end() && it->second) {
            it->second->fDisconnect = true;
            s.h().peerman->FinalizeNode(*it->second);
            it->second = nullptr;
        }
    } else if (act == "Mine" || act == "StaleCheck" ||
               act.rfind("Request_", 0) == 0 || act.rfind("Abort_", 0) == 0 ||
               act.rfind("StartSync_", 0) == 0) {
    } else {
        std::fprintf(stderr, "outbound unknown action: %s\n", act.c_str());
        std::abort();
    }

    bool ok = check_state(s, cur, act_name);
    s.prev = std::move(cur);
    return ok;
}

int on_bfs_reset(void* raw, size_t)
{
    auto* s = static_cast<Session*>(raw);
    return s->record_check(reset_session(*s));
}

int on_bfs_step(void* raw, const char* act_name, size_t, size_t)
{
    auto* s = static_cast<Session*>(raw);
    return s->record_check(apply_step(*s, act_name));
}

size_t on_bfs_save(void* raw, void** buf)
{
    auto* s = static_cast<Session*>(raw);
    s->hp.reset();
    return s->save(buf);
}

int run_bfs_mode()
{
    Session s;
    s.abort_on_mismatch = false;
    int rc = run_bfs_ctx(on_bfs_reset, on_bfs_step, s, on_bfs_save);
    s.hp.reset();
    return rc;
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 2) return 0;
    static Session s;
    s.abort_on_mismatch = true;
    return run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) { reset_session(s); },
        [&](const char* act, size_t) {
            apply_step(s, act);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
