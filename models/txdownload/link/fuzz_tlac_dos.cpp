#include "../../../tools/fuzz_tlac_common.h"
#include "txreq_dos_cfg.h"

#include <node/txdownloadman_impl.h>
#include <txmempool.h>
#include <uint256.h>
#include <util/chaintype.h>
#include <util/time.h>
#include <util/translation.h>

#include <algorithm>
#include <memory>

const TranslateFn G_TRANSLATION_FUN{nullptr};

namespace {

using namespace std::chrono_literals;

constexpr size_t MAX_STEPS = 12;

uint256 MakeHash(uint64_t a, uint64_t b)
{
    uint256 h;
    std::fill(h.begin(), h.end(), 0);
    for (int i = 0; i < 8; ++i) {
        h.begin()[i] = static_cast<unsigned char>((a >> (8 * i)) & 0xff);
        h.begin()[8 + i] = static_cast<unsigned char>((b >> (8 * i)) & 0xff);
    }
    return h;
}

uint256 FindTargetHash(const std::vector<NodeId>& order)
{
    for (uint64_t k = 1; k < 100000; ++k) {
        TxRequestTracker tr(true);
        uint256 h = MakeHash(0xdeadbeefULL, k);
        GenTxid g = GenTxid{Wtxid::FromUint256(h)};
        for (NodeId id : order) {
            tr.ReceivedInv(id, g, true, 0us);
        }
        bool ok = true;
        for (size_t i = 0; i < order.size(); ++i) {
            auto r = tr.GetRequestable(order[i], 0us);
            if (r.size() != 1) {
                ok = false;
                break;
            }
            tr.RequestedTx(order[i], h, 60s);
            tr.ReceivedResponse(order[i], h);
        }
        if (ok) return h;
    }
    std::abort();
}

struct Session {
    std::vector<std::string> names;
    std::vector<std::string> prefs;
    std::vector<std::string> relayp;
    std::vector<std::string> txid_only;
    uint256 target_hash;
    GenTxid target_wtx{Wtxid::FromUint256(uint256{})};
    GenTxid target_tx{Txid::FromUint256(uint256{})};

    std::unique_ptr<CTxMemPool> mempool;
    std::unique_ptr<node::TxDownloadManagerImpl> mgr;
    std::map<std::string, NodeId> ids;
    std::map<std::string, bool> conn;
    std::map<std::string, bool> is_wtxid;
    std::chrono::microseconds now{1000s};
    uint64_t filler_seq{1};
    bool last_dropped{false};
    bool last_ann_ret{false};
    int expired{0};

    Session()
        : names(txreq_peers()), prefs(txreq_prefs()), relayp(txreq_relayp()), txid_only(txreq_txid_only())
    {
        std::vector<NodeId> order;
        NodeId nid = 1;
        for (const auto& p : names) {
            ids[p] = nid;
            order.push_back(nid);
            ++nid;
        }
        target_hash = FindTargetHash(order);
        target_wtx = GenTxid{Wtxid::FromUint256(target_hash)};
        target_tx = GenTxid{Txid::FromUint256(target_hash)};
    }

    void Reset()
    {
        mgr.reset();
        bilingual_str err;
        mempool = std::make_unique<CTxMemPool>(CTxMemPool::Options{}, err);
        mgr = std::make_unique<node::TxDownloadManagerImpl>(node::TxDownloadOptions{*mempool, true});
        for (const auto& p : names) {
            NodeId nid = ids.at(p);
            conn[p] = true;
            bool is_pref = std::find(prefs.begin(), prefs.end(), p) != prefs.end();
            bool is_rp = std::find(relayp.begin(), relayp.end(), p) != relayp.end();
            bool wtx = std::find(txid_only.begin(), txid_only.end(), p) == txid_only.end();
            is_wtxid[p] = wtx;
            mgr->ConnectedPeer(nid, node::TxDownloadConnectionInfo{is_pref, is_rp, wtx});
        }
        now = 1000s;
        filler_seq = 1;
        last_dropped = false;
        last_ann_ret = false;
        expired = 0;
    }

    void FillAnn(const std::string& p)
    {
        NodeId id = ids.at(p);
        for (int i = 0; i < node::MAX_PEER_TX_ANNOUNCEMENTS; ++i) {
            uint256 fh = MakeHash(1, filler_seq++);
            mgr->AddTxAnnouncement(id, GenTxid{Wtxid::FromUint256(fh)}, now + 3600s);
        }
        last_dropped = false;
    }

    void Overload(const std::string& p)
    {
        NodeId id = ids.at(p);
        for (int i = 0; i < node::MAX_PEER_TX_REQUEST_IN_FLIGHT; ++i) {
            uint256 fh = MakeHash(2, filler_seq++);
            mgr->m_txrequest.ReceivedInv(id, GenTxid{Wtxid::FromUint256(fh)}, true, now);
            mgr->m_txrequest.RequestedTx(id, fh, now + 3600s);
        }
        last_dropped = false;
    }

    void Announce(const std::string& p)
    {
        NodeId id = ids.at(p);
        size_t before = mgr->m_txrequest.Count(id);
        last_ann_ret = mgr->AddTxAnnouncement(id, is_wtxid.at(p) ? target_wtx : target_tx, now);
        size_t after = mgr->m_txrequest.Count(id);
        last_dropped = (after == before);
    }

    void Request(const std::string& p)
    {
        NodeId id = ids.at(p);
        (void)mgr->GetRequestsToSend(id, now);
        last_dropped = false;
    }

    void NotFound(const std::string& p)
    {
        NodeId id = ids.at(p);
        mgr->ReceivedNotFound(id, {is_wtxid.at(p) ? target_wtx : target_tx});
        last_dropped = false;
    }

    void AdvanceSmall()
    {
        now += 2s;
        last_dropped = false;
    }

    void Expire(const std::string& p)
    {
        now += 61s;
        std::vector<std::pair<NodeId, GenTxid>> exp;
        (void)mgr->m_txrequest.GetRequestable(ids.at(p), now, &exp);
        for (const auto& [nid, g] : exp) {
            if (g.ToUint256() == target_hash) ++expired;
        }
        last_dropped = false;
    }

    void Disconnect(const std::string& p)
    {
        NodeId id = ids.at(p);
        mgr->DisconnectedPeer(id);
        conn[p] = false;
        last_dropped = false;
    }

    bool ApplyAction(const char* act, const std::string& prev_req_peer)
    {
        if (std::strcmp(act, "AdvanceSmall") == 0 || std::strcmp(act, "LinkAdvanceSmall") == 0) {
            AdvanceSmall();
            return true;
        }
        if (std::strcmp(act, "Expire") == 0 || std::strcmp(act, "LinkExpire") == 0) {
            Expire(prev_req_peer.empty() ? names.front() : prev_req_peer);
            return true;
        }
        std::string s(act);
        auto pos = s.find('_');
        if (pos == std::string::npos) return false;
        std::string op = s.substr(0, pos);
        std::string p = s.substr(pos + 1);
        if (op == "FillAnn") {
            FillAnn(p);
        } else if (op == "Overload") {
            Overload(p);
        } else if (op == "Announce") {
            Announce(p);
        } else if (op == "Request") {
            Request(p);
        } else if (op == "NotFound") {
            NotFound(p);
        } else if (op == "Disconnect") {
            Disconnect(p);
        } else {
            return false;
        }
        return true;
    }
};

struct VarIdx {
    int conn{-1};
    int tState{-1};
    int expired{-1};
    int lastDropped{-1};
    int peerAnn{-1};
    int peerInFlight{-1};
    int totalTracked{-1};
};

VarIdx g_v;
Session* g_core = nullptr;

std::string find_req_peer(const std::vector<std::string>& peers)
{
    tlac_v v_ts = tlac_common::cur_var(g_v.tState);
    for (const auto& p : peers) {
        tlac_v sv = 0;
        if (tlac_common::fcn_try_get_str(v_ts, p, &sv) && std::strcmp(tlac_common::as_cstr(sv), "req") == 0) {
            return p;
        }
    }
    return peers.empty() ? std::string{} : peers.front();
}

bool check_obs(Session& s, size_t step, const char* act, bool abort_on_mismatch)
{
    tlac_v v_conn = tlac_common::cur_var(g_v.conn);
    tlac_v v_ann = tlac_common::cur_var(g_v.peerAnn);
    tlac_v v_inf = tlac_common::cur_var(g_v.peerInFlight);
    bool bad = false;

    for (const auto& p : s.names) {
        tlac_v vc = 0, va = 0, vi = 0;
        if (!tlac_common::fcn_try_get_str(v_conn, p, &vc) ||
            !tlac_common::fcn_try_get_str(v_ann, p, &va) ||
            !tlac_common::fcn_try_get_str(v_inf, p, &vi)) {
            bad = true;
            break;
        }
        int mc = tlac_common::as_bool(vc) ? 1 : 0;
        int64_t mann = tlac_common::as_int(va);
        int64_t minf = tlac_common::as_int(vi);

        NodeId id = s.ids.at(p);
        int cc = s.conn.at(p) ? 1 : 0;
        int64_t cann = static_cast<int64_t>(s.mgr->m_txrequest.Count(id));
        int64_t cinf = static_cast<int64_t>(s.mgr->m_txrequest.CountInFlight(id));
        if (cc != mc || cann != mann || cinf != minf) {
            return tlac_common::mismatch(abort_on_mismatch,
                                         "txreq_dos mismatch step %zu (%s) peer %s: got=(%d,%lld,%lld) exp=(%d,%lld,%lld)",
                                         step, act, p.c_str(), cc, (long long)cann, (long long)cinf,
                                         mc, (long long)mann, (long long)minf);
        }
    }

    if (bad) {
        if (abort_on_mismatch) std::abort();
        return false;
    }

    int64_t m_tot = tlac_common::as_int(tlac_common::cur_var(g_v.totalTracked));
    if (m_tot < 0) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txreq_dos invalid totalTracked step %zu (%s): model=%lld",
                                     step, act, (long long)m_tot);
    }

    const uint64_t c_tot = static_cast<uint64_t>(s.mgr->m_txrequest.Size());
    if (c_tot != static_cast<uint64_t>(m_tot)) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txreq_dos totalTracked mismatch step %zu (%s): got=%llu exp=%lld",
                                     step, act, (unsigned long long)c_tot, (long long)m_tot);
    }

    if (s.last_ann_ret) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txreq_dos unexpected AddTxAnnouncement=true step %zu (%s)",
                                     step, act);
    }

    int c_drop = s.last_dropped ? 1 : 0;
    int m_drop = tlac_common::as_bool(tlac_common::cur_var(g_v.lastDropped)) ? 1 : 0;
    int64_t m_exp = tlac_common::as_int(tlac_common::cur_var(g_v.expired));

    int64_t c_exp = std::min(s.expired, 2);
    if (c_drop != m_drop || c_exp != m_exp) {
        return tlac_common::mismatch(abort_on_mismatch,
                                     "txreq_dos mismatch step %zu (%s): got=(drop=%d,exp=%lld) exp=(drop=%d,exp=%lld)",
                                     step, act, c_drop, (long long)c_exp, m_drop, (long long)m_exp);
    }

    return true;
}

void cleanup_all()
{
    delete g_core;
    g_core = nullptr;
}

void ensure_core()
{
    if (!g_core) g_core = new Session();
}

void init_once()
{
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    std::atexit(cleanup_all);
    tlac_common::init_model();
    g_v.conn = tlac_common::var_index("conn");
    g_v.tState = tlac_common::var_index("tState");
    g_v.expired = tlac_common::var_index("expired");
    g_v.lastDropped = tlac_common::var_index("lastDropped");
    g_v.peerAnn = tlac_common::var_index("peerAnn");
    g_v.peerInFlight = tlac_common::var_index("peerInFlight");
    g_v.totalTracked = tlac_common::var_index("totalTracked");
}

int run_bfs_mode()
{
    std::string prev_req_peer;
    return tlac_common::run_bfs(
        [&](size_t) {
            ensure_core();
            g_core->Reset();
            prev_req_peer = find_req_peer(g_core->names);
            return check_obs(*g_core, 0, "Init", false);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act, prev_req_peer)) {
                return tlac_common::mismatch(false, "txreq_dos unknown action: %s", act);
            }
            prev_req_peer = find_req_peer(g_core->names);
            return check_obs(*g_core, step_idx, act, false);
        },
        []() {
            if (tlac_common::is_bfs_shard()) cleanup_all();
        });
}

int run_fuzz_mode(const uint8_t* data, size_t size)
{
    ensure_core();
    std::string prev_req;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, false,
        [&](size_t) {
            g_core->Reset();
            prev_req = find_req_peer(g_core->names);
            check_obs(*g_core, 0, "Init", true);
        },
        [&](const char* act, size_t step_idx) {
            if (!g_core->ApplyAction(act, prev_req)) std::abort();
            prev_req = find_req_peer(g_core->names);
            check_obs(*g_core, step_idx, act, true);
            return true;
        });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_mode)
