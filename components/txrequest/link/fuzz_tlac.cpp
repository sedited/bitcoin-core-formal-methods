#include "../../../tools/fuzz_tlac_common.h"

#include <primitives/transaction.h>
#include <txrequest.h>
#include <uint256.h>

#include <algorithm>
#include <array>
#include <memory>

namespace {

constexpr size_t MAX_STEPS = 200;

struct VarIdx {
    int ann{-1};
    int now{-1};
    int rank{-1};
    int req{-1};
    int cand{-1};
};

struct AnnEntry {
    std::string st;
    int64_t t{0};
    bool pref{false};
    bool wtxid{false};
};

struct ModelState {
    std::map<std::pair<std::string, std::string>, AnnEntry> ann;
    int64_t now{0};
    std::vector<std::string> req;
    std::map<std::string, std::vector<std::string>> cand;
};

VarIdx g_v;
std::map<std::vector<int>, std::vector<uint256>> g_hash_cache;
uint64_t g_hash_cursor = 1;

uint256 make_uint256(uint64_t x)
{
    uint256 u;
    std::memset(u.data(), 0, 32);
    for (int i = 0; i < 8; ++i) {
        u.data()[i] = static_cast<uint8_t>((x >> (8 * i)) & 0xff);
    }
    return u;
}

uint256 find_hash_for_rank(const std::vector<int>& ranks, size_t need_idx)
{
    auto& vec = g_hash_cache[ranks];
    if (vec.size() > need_idx) return vec[need_idx];
    TxRequestTracker probe(true);
    const size_t n = ranks.size();
    while (vec.size() <= need_idx) {
        uint256 cand = make_uint256(g_hash_cursor++);
        std::vector<uint64_t> prios(n);
        for (size_t i = 0; i < n; ++i) {
            prios[i] = probe.ComputePriority(cand, static_cast<NodeId>(i), false);
        }
        bool ok = true;
        for (size_t i = 0; i < n && ok; ++i) {
            for (size_t j = i + 1; j < n && ok; ++j) {
                if (prios[i] == prios[j]) {
                    ok = false;
                } else if ((ranks[i] < ranks[j]) != (prios[i] < prios[j])) {
                    ok = false;
                }
            }
        }
        if (ok) vec.push_back(cand);
    }
    return vec[need_idx];
}

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    tlac_common::init_model();
    g_v.ann = tlac_common::var_index("ann");
    g_v.now = tlac_common::var_index("now");
    g_v.rank = tlac_common::var_index("rank");
    g_v.req = tlac_common::var_index("req");
    g_v.cand = tlac_common::var_index("cand");
}

ModelState read_model_state()
{
    using namespace tlac_common;
    ModelState ms;
    tlac_v ann = cur_var(g_v.ann);
    for (size_t i = 0, len = tlac_v_len(ann); i < len; ++i) {
        tlac_v k = tlac_v_fcn_key(ann, i);
        tlac_v v = tlac_v_fcn_val(ann, i);
        AnnEntry e;
        e.st = rec_str(v, "st");
        e.t = rec_int(v, "t");
        e.pref = rec_bool(v, "pref");
        e.wtxid = rec_bool(v, "wtxid");
        ms.ann[{fcn_str_at(k, 1), fcn_str_at(k, 2)}] = std::move(e);
    }
    ms.now = as_int(cur_var(g_v.now));
    ms.req = to_str_vec(cur_var(g_v.req));
    tlac_v cand = cur_var(g_v.cand);
    for (size_t i = 0, len = tlac_v_len(cand); i < len; ++i) {
        ms.cand[as_str(tlac_v_fcn_key(cand, i))] = to_str_vec(tlac_v_fcn_val(cand, i));
    }
    return ms;
}

struct Session {
    std::unique_ptr<TxRequestTracker> tracker;
    std::vector<std::string> peers;
    std::vector<std::string> hashes;
    std::map<std::string, NodeId> peer_id;
    std::map<std::string, uint256> hash_val;
    std::map<uint256, std::string> val_to_hash;
    ModelState prev;
    bool abort_on_mismatch{true};
    uint64_t reported{0};
};

bool report_mismatch(Session& s, const char* act, const std::string& msg)
{
    if (s.reported < 5) {
        ++s.reported;
        return tlac_common::mismatch(s.abort_on_mismatch, "txrequest mismatch (%s): %s", act, msg.c_str());
    }
    if (s.abort_on_mismatch) std::abort();
    return false;
}

bool check_state(Session& s, const ModelState& cur, const char* act)
{
    size_t exp_total = 0;
    for (const auto& [k, e] : cur.ann) {
        if (e.st != "-") ++exp_total;
    }
    if (s.tracker->Size() != exp_total) {
        return report_mismatch(s, act, "Size model=" + std::to_string(exp_total) + " core=" + std::to_string(s.tracker->Size()));
    }
    for (const auto& p : s.peers) {
        NodeId pid = s.peer_id[p];
        size_t exp_cnt = 0, exp_if = 0, exp_cand = 0;
        for (const auto& h : s.hashes) {
            const std::string& st = cur.ann.at({p, h}).st;
            if (st != "-") ++exp_cnt;
            if (st == "Q") ++exp_if;
            if (st == "D" || st == "R" || st == "B") ++exp_cand;
        }
        if (s.tracker->Count(pid) != exp_cnt) {
            return report_mismatch(s, act, "Count(" + p + ") model=" + std::to_string(exp_cnt) + " core=" + std::to_string(s.tracker->Count(pid)));
        }
        if (s.tracker->CountInFlight(pid) != exp_if) {
            return report_mismatch(s, act, "CountInFlight(" + p + ") model=" + std::to_string(exp_if) + " core=" + std::to_string(s.tracker->CountInFlight(pid)));
        }
        if (s.tracker->CountCandidates(pid) != exp_cand) {
            return report_mismatch(s, act, "CountCandidates(" + p + ") model=" + std::to_string(exp_cand) + " core=" + std::to_string(s.tracker->CountCandidates(pid)));
        }
    }
    for (const auto& h : s.hashes) {
        std::vector<NodeId> core_peers;
        s.tracker->GetCandidatePeers(s.hash_val[h], core_peers);
        std::vector<NodeId> exp_peers;
        for (const auto& p : cur.cand.at(h)) exp_peers.push_back(s.peer_id.at(p));
        if (core_peers != exp_peers) {
            std::string m, c;
            for (NodeId x : exp_peers) m += std::to_string(x) + " ";
            for (NodeId x : core_peers) c += std::to_string(x) + " ";
            return report_mismatch(s, act, "GetCandidatePeers(" + h + ") model=[" + m + "] core=[" + c + "]");
        }
    }
    return true;
}

bool reset_session(Session& s)
{
    using namespace tlac_common;
    s.peers.clear();
    s.hashes.clear();
    s.peer_id.clear();
    s.hash_val.clear();
    s.val_to_hash.clear();

    tlac_v rank = cur_var(g_v.rank);
    std::map<std::string, std::map<std::string, int>> rmap;
    for (size_t i = 0, nh = tlac_v_len(rank); i < nh; ++i) {
        std::string h = as_str(tlac_v_fcn_key(rank, i));
        tlac_v perm = tlac_v_fcn_val(rank, i);
        for (size_t j = 0, np = tlac_v_len(perm); j < np; ++j) {
            rmap[h][as_str(tlac_v_fcn_key(perm, j))] = as_i32(tlac_v_fcn_val(perm, j));
        }
    }
    for (const auto& [h, _] : rmap) s.hashes.push_back(h);
    if (!rmap.empty()) {
        for (const auto& [p, _] : rmap.begin()->second) s.peers.push_back(p);
    }
    for (size_t i = 0; i < s.peers.size(); ++i) {
        s.peer_id[s.peers[i]] = static_cast<NodeId>(i);
    }
    std::map<std::vector<int>, size_t> used_per_rank;
    for (const auto& h : s.hashes) {
        std::vector<int> rv;
        rv.reserve(s.peers.size());
        for (const auto& p : s.peers) rv.push_back(rmap[h][p]);
        size_t idx = used_per_rank[rv]++;
        uint256 u = find_hash_for_rank(rv, idx);
        s.hash_val[h] = u;
        s.val_to_hash[u] = h;
    }
    s.tracker = std::make_unique<TxRequestTracker>(true);
    s.prev = read_model_state();
    return check_state(s, s.prev, "Init");
}

bool split_two(const std::string& rest, std::string& a, std::string& b)
{
    auto pos = rest.find('_');
    if (pos == std::string::npos) return false;
    a = rest.substr(0, pos);
    b = rest.substr(pos + 1);
    return true;
}

bool apply_step(Session& s, const char* act_name)
{
    ModelState cur = read_model_state();
    std::string act = act_name ? act_name : "";

    if (act.rfind("Inv_", 0) == 0) {
        std::string p, h;
        if (!split_two(act.substr(4), p, h)) std::abort();
        const auto& e = cur.ann.at({p, h});
        GenTxid gtxid = e.wtxid ? GenTxid{Wtxid::FromUint256(s.hash_val.at(h))}
                                : GenTxid{Txid::FromUint256(s.hash_val.at(h))};
        s.tracker->ReceivedInv(s.peer_id.at(p), gtxid, e.pref,
                               std::chrono::microseconds{e.t * 1000000LL});
    } else if (act.rfind("Disc_", 0) == 0) {
        std::string p = act.substr(5);
        s.tracker->DisconnectedPeer(s.peer_id.at(p));
    } else if (act.rfind("ForgetType_", 0) == 0) {
        std::string h, w;
        if (!split_two(act.substr(11), h, w)) std::abort();
        bool is_wtxid = (w == "1");
        GenTxid gtxid = is_wtxid ? GenTxid{Wtxid::FromUint256(s.hash_val.at(h))}
                                 : GenTxid{Txid::FromUint256(s.hash_val.at(h))};
        s.tracker->ForgetTxHashOfType(gtxid);
    } else if (act.rfind("Forget_", 0) == 0) {
        std::string h = act.substr(7);
        s.tracker->ForgetTxHash(s.hash_val.at(h));
    } else if (act.rfind("Resp_", 0) == 0) {
        std::string p, h;
        if (!split_two(act.substr(5), p, h)) std::abort();
        s.tracker->ReceivedResponse(s.peer_id.at(p), s.hash_val.at(h));
    } else if (act.rfind("ArbReq_", 0) == 0) {
        std::string p, h;
        if (!split_two(act.substr(7), p, h)) std::abort();
        const auto& e = cur.ann.at({p, h});
        s.tracker->RequestedTx(s.peer_id.at(p), s.hash_val.at(h),
                               std::chrono::microseconds{e.t * 1000000LL});
    } else if (act.rfind("GetRequestable_", 0) == 0) {
        std::string p = act.substr(15);
        std::vector<GenTxid> got = s.tracker->GetRequestable(s.peer_id.at(p), std::chrono::microseconds{s.prev.now * 1000000LL});
        std::vector<std::string> core_req;
        for (const auto& g : got) {
            auto it = s.val_to_hash.find(g.ToUint256());
            if (it == s.val_to_hash.end()) {
                return report_mismatch(s, act_name, "GetRequestable returned unknown hash");
            }
            if (g.IsWtxid() != cur.ann.at({p, it->second}).wtxid) {
                return report_mismatch(s, act_name, "GetRequestable(" + p + ") wtxid mismatch for " + it->second);
            }
            core_req.push_back(it->second);
        }
        if (core_req != cur.req) {
            std::string m, c;
            for (const auto& h : cur.req) m += h + " ";
            for (const auto& h : core_req) c += h + " ";
            return report_mismatch(s, act_name, "GetRequestable(" + p + ") model=[" + m + "] core=[" + c + "]");
        }
        for (const auto& g : got) {
            const std::string& h = s.val_to_hash.at(g.ToUint256());
            s.tracker->RequestedTx(s.peer_id.at(p), g.ToUint256(),
                                   std::chrono::microseconds{cur.ann.at({p, h}).t * 1000000LL});
        }
    } else if (act == "LTick" || act == "LBack") {
    } else {
        std::fprintf(stderr, "txrequest unknown action: %s\n", act.c_str());
        std::abort();
    }

    bool ok = check_state(s, cur, act_name);
    s.prev = std::move(cur);
    return ok;
}

int run_bfs_mode()
{
    Session s;
    s.abort_on_mismatch = false;
    return tlac_common::run_bfs(
        [&](size_t) { return reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); });
}

int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 2) return 0;
    Session s;
    s.abort_on_mismatch = true;
    return tlac_common::run_fuzz_trace(
        data, size, MAX_STEPS, true,
        [&](size_t) { reset_session(s); },
        [&](const char* act, size_t) { return apply_step(s, act); });
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
