#include "../../../tools/fuzz_tlac_common.h"

#include <addrman.h>
#include <chainparams.h>
#include <consensus/amount.h>
#include <net.h>
#include <net_processing.h>
#include <netmessagemaker.h>
#include <node/protocol_version.h>
#include <protocol.h>
#include <random.h>
#include <test/util/net.h>
#include <test/util/setup_common.h>
#include <test/util/validation.h>
#include <util/time.h>
#include <validation.h>

#include <array>
#include <deque>
#include <functional>
#include <memory>

#include "fuzz_tlac_np.h"

const std::function<std::vector<const char*>()> G_TEST_COMMAND_LINE_ARGUMENTS = []() {
    return std::vector<const char*>{};
};
const std::function<std::string()> G_TEST_GET_FULL_NAME = []() {
    return std::string{"handshake_fuzz_tlac"};
};

#ifndef HANDSHAKE_CONN
#define HANDSHAKE_CONN 0
#endif
#ifndef HANDSHAKE_ROUTABLE
#define HANDSHAKE_ROUTABLE 1
#endif
#ifndef HANDSHAKE_RECON
#define HANDSHAKE_RECON 1
#endif

namespace {

using namespace tlac_common;

constexpr ServiceFlags SERVICES{ServiceFlags(NODE_NETWORK | NODE_WITNESS)};
constexpr int CFG_CONN = HANDSHAKE_CONN;
constexpr bool CFG_ROUTABLE = (HANDSHAKE_ROUTABLE != 0);
constexpr bool CFG_RECON = (HANDSHAKE_RECON != 0);
constexpr size_t MAX_STEPS = 32;

const std::set<std::string> UNMODELLED{"getaddr", "sendheaders", "feefilter", "ping", "getheaders", "addr", "addrv2"};

struct Sent {
    CAddress addr;
    std::string type;
    std::vector<unsigned char> data;
};

struct MsgVal {
    std::string t;
    int a = 0;
    int c = 0;
    int d = 0;
};

struct ModelObs {
    bool disc = false;
    bool conn = false;
    int ver = 0;
    bool rly = false;
    int hb = 0;
    bool fee = false;
    bool wtx = false;
    bool a2 = false;
    std::string rc;
    std::string probe_tx;
    std::string probe_addr;
    std::vector<MsgVal> ch_l;
    std::string ch_l_fmt;
    std::string outs;
};

struct VarIdx {
    int n = -1;
    int ch = -1;
    int probe = -1;
};

std::unique_ptr<TestingSetup> g_setup;
std::unique_ptr<ConnmanTestMsg> g_connman;
std::unique_ptr<PeerManager> g_peerman;
std::vector<Sent> g_sent;
NodeId g_next_id = 0;
NodeSeconds g_t0{std::chrono::seconds{1700000000}};
VarIdx g_v;
bool g_model_initialized = false;
bool g_core_initialized = false;

void cleanup_worker_tmp()
{
    if (g_connman && g_peerman) {
        for (CNode* n : g_connman->TestNodes()) g_peerman->FinalizeNode(*n);
        g_connman->ClearTestNodes();
    }
    g_peerman.reset();
    g_connman.reset();
    g_setup.reset();
    cleanup_pid_tmp();
}

void ensure_worker_tmp()
{
    static bool registered = false;
    init_pid_tmp("handshake_tlac");
    if (!registered) {
        registered = true;
        std::atexit(cleanup_worker_tmp);
    }
}

CAddress rand_addr()
{
    CAddress a;
    do {
        a = CAddress{CService{CNetAddr{in_addr{g_setup->m_rng.rand32()}}, 8333}, SERVICES};
    } while (!a.IsRoutable());
    return a;
}

void init_model_once()
{
    if (g_model_initialized) return;
    g_model_initialized = true;
    init_model();
    g_v.n = var_index("n");
    g_v.ch = var_index("ch");
    g_v.probe = var_index("probe");
}

void ensure_core_once()
{
    if (g_core_initialized) return;
    g_core_initialized = true;
    ensure_worker_tmp();

    g_setup = std::make_unique<TestingSetup>();
    SetMockTime(g_t0);
    static_cast<TestChainstateManager&>(*g_setup->m_node.chainman).JumpOutOfIbd();
    g_connman = std::make_unique<ConnmanTestMsg>(0x1337, 0x1337, *g_setup->m_node.addrman, *g_setup->m_node.netgroupman, Params());
    PeerManager::Options opts;
    opts.reconcile_txs = CFG_RECON;
    g_peerman = PeerManager::make(*g_connman, *g_setup->m_node.addrman, nullptr, *g_setup->m_node.chainman, *g_setup->m_node.mempool, *g_setup->m_node.warnings, opts);
    g_connman->SetMsgProc(g_peerman.get());
    g_connman->SetCaptureMessages(true);
    CaptureMessage = [](const CAddress& addr, const std::string& type, std::span<const unsigned char> data, bool in) {
        if (!in) g_sent.push_back({addr, type, {data.begin(), data.end()}});
    };
    std::vector<CAddress> v;
    for (int i = 0; i < 64; ++i) {
        CAddress a = rand_addr();
        a.nTime = g_t0 - std::chrono::hours{1};
        v.push_back(a);
    }
    g_setup->m_node.addrman->Add(v, rand_addr());
}

CAddress local_addr()
{
    CAddress a;
    do {
        a = CAddress{CService{CNetAddr{in_addr{htonl((10u << 24) | (g_setup->m_rng.rand32() & 0xffffffu))}}, 8333}, SERVICES};
    } while (a.IsRoutable());
    return a;
}

std::string fmt_msg(const MsgVal& m)
{
    if (m.t == "version") return "version:" + std::to_string(m.a) + ":" + std::to_string(m.c) + ":" + std::to_string(m.d);
    if (m.t == "sendtxrcncl") return "sendtxrcncl:" + std::to_string(m.a);
    if (m.t == "sendcmpct") return "sendcmpct:" + std::to_string(m.a) + ":" + std::to_string(m.c);
    return m.t;
}

MsgVal decode_msg(tlac_v mv)
{
    MsgVal m;
    m.t = rec_str(mv, "t");
    m.a = static_cast<int>(rec_int(mv, "a"));
    m.c = static_cast<int>(rec_int(mv, "c"));
    m.d = static_cast<int>(rec_int(mv, "d"));
    return m;
}

ModelObs read_model_obs()
{
    std::array<tlac_v, 16> vs{};
    read_cur_vars(vs.data(), static_cast<int>(vs.size()));
    ModelObs obs;
    tlac_v nl = fcn_get_str(vs[g_v.n], "L");
    obs.disc = rec_bool(nl, "disc");
    obs.conn = rec_bool(nl, "conn");
    obs.ver = static_cast<int>(rec_int(nl, "ver"));
    obs.rly = rec_bool(nl, "rly");
    obs.hb = static_cast<int>(rec_int(nl, "hb"));
    obs.fee = rec_bool(nl, "fee");
    obs.wtx = rec_bool(nl, "wtx");
    obs.a2 = rec_bool(nl, "a2");
    obs.rc = rec_str(nl, "rc");
    obs.probe_tx = rec_str(vs[g_v.probe], "tx");
    obs.probe_addr = rec_str(vs[g_v.probe], "addr");

    tlac_v chl = fcn_get_str(vs[g_v.ch], "L");
    for (size_t i = 1, l_len = tlac_v_len(chl); i <= l_len; ++i) {
        obs.ch_l.push_back(decode_msg(fcn_get_int(chl, static_cast<int64_t>(i))));
        if (!obs.ch_l_fmt.empty()) obs.ch_l_fmt += ",";
        obs.ch_l_fmt += fmt_msg(obs.ch_l.back());
    }

    tlac_v chp = fcn_get_str(vs[g_v.ch], "P");
    for (size_t i = 1, p_len = tlac_v_len(chp); i <= p_len; ++i) {
        std::string tok = fmt_msg(decode_msg(fcn_get_int(chp, static_cast<int64_t>(i))));
        if (!obs.outs.empty()) obs.outs += ",";
        obs.outs += tok;
    }
    return obs;
}

struct Session {
    CNode* node = nullptr;
    std::string outs;
    std::deque<MsgVal> pending;
    ModelObs last_obs;
    bool active = false;

    void End()
    {
        if (g_connman && g_peerman) {
            for (CNode* n : g_connman->TestNodes()) g_peerman->FinalizeNode(*n);
            g_connman->ClearTestNodes();
        }
        g_sent.clear();
        node = nullptr;
        outs.clear();
        pending.clear();
        active = false;
    }

    void Begin()
    {
        ensure_core_once();
        End();
        SetMockTime(g_t0);
        ConnectionType ct = CFG_CONN == 0 ? ConnectionType::INBOUND : CFG_CONN == 1 ? ConnectionType::OUTBOUND_FULL_RELAY : ConnectionType::BLOCK_RELAY;
        node = new CNode{++g_next_id, nullptr, CFG_ROUTABLE ? rand_addr() : local_addr(), 0, 0, CAddress{}, "", ct, false, 0};
        g_peerman->InitializeNode(*node, SERVICES);
        g_connman->AddTestNode(*node);
        outs.clear();
        active = true;
    }

    std::vector<Sent> Take(CNode& n)
    {
        std::vector<Sent> r;
        for (auto& m : g_sent) {
            if (m.addr == n.addr) r.push_back(m);
        }
        std::erase_if(g_sent, [&](const Sent& m) { return m.addr == n.addr; });
        g_connman->FlushSendBuffer(n);
        n.fPauseSend = false;
        return r;
    }

    void Collect()
    {
        for (auto& m : Take(*node)) {
            if (UNMODELLED.contains(m.type)) continue;
            std::string tok = m.type;
            DataStream s{m.data};
            if (m.type == "version") {
                int32_t v;
                uint64_t my_services, your_services;
                int64_t my_time;
                CService your_addr;
                s >> v >> my_services >> my_time >> your_services >> CNetAddr::V1(your_addr);
                int y = your_addr == CService{} ? 0 : your_addr == CService{node->addr} ? 1 : 2;
                tok += ":" + std::to_string(v) + ":" + std::to_string(int(m.data.back())) + ":" + std::to_string(y);
            } else if (m.type == "sendtxrcncl") {
                uint32_t v;
                s >> v;
                tok += ":" + std::to_string(v);
            } else if (m.type == "sendcmpct") {
                uint8_t hb;
                uint64_t v;
                s >> hb >> v;
                tok += ":" + std::to_string(hb) + ":" + std::to_string(v);
            }
            outs += (outs.empty() ? "" : ",") + tok;
        }
    }

    CSerializedNetMsg MakeMsg(const MsgVal& m)
    {
        if (m.t == "version") {
            return NetMsg::Make(NetMsgType::VERSION, int32_t(m.a), Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                uint64_t{g_setup->m_rng.rand64() | 1}, std::string{}, int32_t{0}, bool(m.c));
        }
        if (m.t == "version_long") {
            return NetMsg::Make(NetMsgType::VERSION, int32_t(m.a), Using<CustomUintFormatter<8>>(SERVICES), int64_t{0},
                                int64_t{0}, CNetAddr::V1(CService{}), int64_t{0}, CNetAddr::V1(CService{}),
                                uint64_t{g_setup->m_rng.rand64() | 1}, std::string(MAX_SUBVERSION_LENGTH + 1, 'x'), int32_t{0}, bool(m.c));
        }
        if (m.t == "sendtxrcncl") return NetMsg::Make(NetMsgType::SENDTXRCNCL, uint32_t(m.a), uint64_t{g_setup->m_rng.rand64()});
        if (m.t == "sendcmpct") return NetMsg::Make(NetMsgType::SENDCMPCT, uint8_t(m.a), uint64_t(m.c));
        if (m.t == "feature") return NetMsg::Make(NetMsgType::FEATURE, std::string{m.a ? "abcd" : "ab"}, std::vector<unsigned char>{});
        if (m.t == "feefilter") return NetMsg::Make(NetMsgType::FEEFILTER, CAmount{m.a ? 1000 : MAX_MONEY + 1});
        if (m.t == "ping") return NetMsg::Make(NetMsgType::PING, uint64_t{g_setup->m_rng.rand64()});
        return NetMsg::Make(m.t);
    }

    void Deliver(CNode& n, CSerializedNetMsg&& m)
    {
        (void)g_connman->ReceiveMsgFrom(n, std::move(m));
        n.fPauseSend = false;
    }

    template <typename F>
    int WaitProbe(CNode& n, F match)
    {
        for (int i = 0; i < 10; ++i) {
            SetMockTime(GetTime<std::chrono::seconds>() + std::chrono::minutes{1});
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                g_peerman->SendMessages(n);
            }
            for (auto& m : Take(n)) {
                int r = match(m);
                if (r >= 0) return r;
            }
        }
        return -1;
    }

    std::string ProbeWtx()
    {
        const bool was_disc = node->fDisconnect.load();
        uint256 h1{g_setup->m_rng.rand256()}, h2{g_setup->m_rng.rand256()};
        Deliver(*node, NetMsg::Make(NetMsgType::INV, std::vector<CInv>{CInv{MSG_TX, h1}, CInv{MSG_WTX, h2}}));
        {
            LOCK(NetEventsInterface::g_msgproc_mutex);
            node->fPauseSend = false;
            g_connman->ProcessMessagesOnce(*node);
        }
        if (!was_disc && node->fDisconnect) return "reject";
        int r = WaitProbe(*node, [&](const Sent& m) -> int {
            if (m.type != NetMsgType::GETDATA) return -1;
            std::vector<CInv> v;
            DataStream{m.data} >> v;
            for (const auto& i : v) {
                if (i.hash == h2) return 1;
                if (i.hash == h1) return 0;
            }
            return -1;
        });
        return r == 1 ? "wtxid" : r == 0 ? "txid" : "none";
    }

    std::string ProbeAddrv2()
    {
        if (node->IsInboundConn()) {
            Deliver(*node, NetMsg::Make(NetMsgType::GETADDR));
            LOCK(NetEventsInterface::g_msgproc_mutex);
            node->fPauseSend = false;
            g_connman->ProcessMessagesOnce(*node);
        } else {
            CNode* h = new CNode{++g_next_id, nullptr, rand_addr(), 0, 0, CAddress{}, "", ConnectionType::INBOUND, false, 0};
            g_connman->AddTestNode(*h);
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                g_connman->Handshake(*h, true, SERVICES, SERVICES, PROTOCOL_VERSION, true);
            }
            Take(*h);
            CAddress a = rand_addr();
            a.nTime = Now<NodeSeconds>();
            Deliver(*h, NetMsg::Make(NetMsgType::ADDR, CAddress::V1_NETWORK(std::vector<CAddress>{a})));
            LOCK(NetEventsInterface::g_msgproc_mutex);
            h->fPauseSend = false;
            g_connman->ProcessMessagesOnce(*h);
        }
        int r = WaitProbe(*node, [](const Sent& m) -> int {
            if (m.type == NetMsgType::ADDRV2) return 1;
            if (m.type == NetMsgType::ADDR) return 0;
            return -1;
        });
        return r == 1 ? "addrv2" : r == 0 ? "addr" : "none";
    }

    bool CheckProbe(bool abort_on_mismatch)
    {
        if (!active || !node) return true;
        std::string a = ProbeAddrv2();
        std::string w = ProbeWtx();
        if (w != last_obs.probe_tx || a != last_obs.probe_addr) {
            return mismatch(abort_on_mismatch, "probe mismatch model=(tx=%s addr=%s) core=(tx=%s addr=%s)",
                            last_obs.probe_tx.c_str(), last_obs.probe_addr.c_str(), w.c_str(), a.c_str());
        }
        return true;
    }

    bool CheckState(const ModelObs& obs, size_t step, const char* act, bool abort_on_mismatch)
    {
        CNodeStateStats st;
        bool c_fee = g_peerman->GetNodeStateStats(node->GetId(), st) && st.m_fee_filter_received > 0;
        bool c_disc = node->fDisconnect.load();
        bool c_conn = node->fSuccessfullyConnected.load();
        int c_ver = node->nVersion.load();
        bool c_rly = node->m_relays_txs.load();
        int c_hb = node->m_bip152_highbandwidth_from.load() ? 1 : 0;
        int c_rc_i = HsReconState(HsReconTracker(*g_peerman), node->GetId());
        std::string c_rc = c_rc_i == 2 ? "reg" : c_rc_i == 1 ? "pre" : "none";
        std::string c_pending;
        for (const auto& m : pending) c_pending += (c_pending.empty() ? "" : ",") + fmt_msg(m);

        if (c_disc != obs.disc || c_conn != obs.conn || c_ver != obs.ver ||
            c_rly != obs.rly || c_hb != obs.hb || c_fee != obs.fee || c_rc != obs.rc || outs != obs.outs) {
            return mismatch(abort_on_mismatch,
                            "step %zu (%s): mismatch model=(d=%d c=%d v=%d r=%d hb=%d fee=%d rc=%s out=%s) "
                            "core=(d=%d c=%d v=%d r=%d hb=%d fee=%d rc=%s out=%s)",
                            step, act,
                            (int)obs.disc, (int)obs.conn, obs.ver, (int)obs.rly, obs.hb, (int)obs.fee, obs.rc.c_str(), obs.outs.c_str(),
                            (int)c_disc, (int)c_conn, c_ver, (int)c_rly, c_hb, (int)c_fee, c_rc.c_str(), outs.c_str());
        }
        if (c_pending != obs.ch_l_fmt) {
            return mismatch(abort_on_mismatch, "step %zu (%s): input queue model=%s harness=%s",
                            step, act, obs.ch_l_fmt.c_str(), c_pending.c_str());
        }
        last_obs = obs;
        return true;
    }

    bool Apply(const char* act, const ModelObs& obs)
    {
        if (std::strcmp(act, "AdvSend") == 0) {
            if (obs.ch_l.empty()) return false;
            pending.push_back(obs.ch_l.back());
            return true;
        }
        if (std::strcmp(act, "SendVersion") == 0) {
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                g_peerman->SendMessages(*node);
            }
            Collect();
            return true;
        }
        if (std::strcmp(act, "Recv") == 0) {
            if (pending.empty()) return false;
            Deliver(*node, MakeMsg(pending.front()));
            pending.pop_front();
            {
                LOCK(NetEventsInterface::g_msgproc_mutex);
                node->fPauseSend = false;
                g_connman->ProcessMessagesOnce(*node);
                g_peerman->SendMessages(*node);
            }
            Collect();
            return true;
        }
        return false;
    }
};

struct BfsCtx : BfsStats {
    Session sess;
    bool prev_failed = false;
};

BfsCtx* g_bfs_ctx = nullptr;

int bfs_reset_cb(void* ud, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    if (c->sess.active && !c->prev_failed) {
        int pr = c->record_check(c->sess.CheckProbe(false));
        if (pr != TLAC_BFS_CB_OK) {
            c->sess.End();
            if (pr == TLAC_BFS_CB_STOP) return TLAC_BFS_CB_STOP;
        }
    }
    c->prev_failed = false;
    c->sess.Begin();
    ModelObs obs = read_model_obs();
    bool ok = c->sess.CheckState(obs, 0, "Init", false);
    if (!ok) c->prev_failed = true;
    return c->record_check(ok);
}

int bfs_step_cb(void* ud, const char* act, size_t step_idx, size_t)
{
    auto* c = static_cast<BfsCtx*>(ud);
    ModelObs obs = read_model_obs();
    if (!c->sess.Apply(act, obs)) {
        std::fprintf(stderr, "unknown action: %s\n", act);
        return TLAC_BFS_CB_STOP;
    }
    bool ok = c->sess.CheckState(obs, step_idx, act, false);
    if (!ok) c->prev_failed = true;
    return c->record_check(ok);
}

void bfs_finish_probe(BfsCtx& c)
{
    if (c.sess.active && !c.prev_failed && c.mismatches < c.max_mismatches) {
        (void)c.record_check(c.sess.CheckProbe(false));
    }
    c.sess.End();
}

size_t bfs_save_cb(void* ud, void** buf)
{
    auto* c = static_cast<BfsCtx*>(ud);
    bfs_finish_probe(*c);
    cleanup_worker_tmp();
    return c->save(buf);
}

void bfs_done_cb()
{
    if (g_bfs_ctx) bfs_finish_probe(*g_bfs_ctx);
}

int run_bfs_mode()
{
    BfsCtx ctx{};
    g_bfs_ctx = &ctx;
    int rc = run_bfs_ctx(bfs_reset_cb, bfs_step_cb, ctx, bfs_save_cb, bfs_stats_merge_cb<BfsCtx>, bfs_done_cb);
    g_bfs_ctx = nullptr;
    return rc;
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    Session sess;
    auto on_reset = [&](size_t) {
        sess.Begin();
        sess.CheckState(read_model_obs(), 0, "Init", true);
    };
    auto on_step = [&](const char* act, size_t step_idx) -> bool {
        ModelObs obs = read_model_obs();
        if (!sess.Apply(act, obs)) mismatch(true, "unknown action: %s", act);
        sess.CheckState(obs, step_idx, act, true);
        return true;
    };
    run_fuzz_trace(data, size, MAX_STEPS, false, on_reset, on_step);
    sess.CheckProbe(true);
    sess.End();
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_model_once, run_bfs_mode, run_fuzz_one)
