#include "../../../tools/fuzz_tlac_common.h"

#include <node/connection_types.h>
#include <node/eviction.h>

#include <algorithm>
#include <random>

#ifndef INB_KNET
#define INB_KNET 0
#endif
#ifndef INB_KPING
#define INB_KPING 0
#endif
#ifndef INB_KTX
#define INB_KTX 0
#endif
#ifndef INB_KBRO
#define INB_KBRO 0
#endif
#ifndef INB_KBLK
#define INB_KBLK 0
#endif

namespace {

using namespace tlac_common;

constexpr size_t KREAL[5] = {4, 8, 4, 8, 4};
constexpr size_t KCFG[5] = {INB_KNET, INB_KPING, INB_KTX, INB_KBRO, INB_KBLK};
constexpr int N_SHUFFLES = 6;

struct VarIdx {
    int att{-1};
    int order{-1};
    int key{-1};
    int ph{-1};
    int res{-1};
};

VarIdx g_v;

void init_once()
{
    static bool done = false;
    if (done) return;
    done = true;
    init_model();
    g_v.att = var_index("att");
    g_v.order = var_index("order");
    g_v.key = var_index("key");
    g_v.ph = var_index("ph");
    g_v.res = var_index("res");
}

Network parse_net(const char* s)
{
    if (std::strcmp(s, "onion") == 0) return NET_ONION;
    if (std::strcmp(s, "i2p") == 0) return NET_I2P;
    if (std::strcmp(s, "cjdns") == 0) return NET_CJDNS;
    return NET_IPV4;
}

NodeEvictionCandidate make_decoy(int id, uint64_t ng, int64_t ping, int64_t tx, int64_t blk, bool relay)
{
    return NodeEvictionCandidate{
        .id = id,
        .m_connected = NodeClock::time_point{std::chrono::seconds{id}},
        .m_min_ping_time = std::chrono::microseconds{ping},
        .m_last_block_time = std::chrono::seconds{blk},
        .m_last_tx_time = std::chrono::seconds{tx},
        .fRelevantServices = true,
        .m_relay_txs = relay,
        .fBloomFilter = false,
        .nKeyedNetGroup = ng,
        .prefer_evict = false,
        .m_is_local = false,
        .m_network = NET_IPV4,
        .m_noban = false,
        .m_conn_type = ConnectionType::INBOUND,
    };
}

std::vector<NodeEvictionCandidate> pad_candidates(const std::vector<NodeEvictionCandidate>& v)
{
    std::vector<NodeEvictionCandidate> p;
    p.reserve(v.size() + 28);
    for (NodeEvictionCandidate c : v) {
        c.nKeyedNetGroup += 100;
        c.m_min_ping_time += std::chrono::microseconds{100};
        c.m_last_tx_time += std::chrono::seconds{10};
        p.push_back(c);
    }
    int id = 1000;
    for (size_t i = KCFG[0]; i < KREAL[0]; ++i, ++id) p.push_back(make_decoy(id, 1000 + id, 1000000, 0, 0, true));
    for (size_t i = KCFG[1]; i < KREAL[1]; ++i, ++id) p.push_back(make_decoy(id, 1, 0, 0, 0, true));
    for (size_t i = KCFG[2]; i < KREAL[2]; ++i, ++id) p.push_back(make_decoy(id, 1, 1000000, 1000, 0, true));
    for (size_t i = KCFG[3]; i < KREAL[3]; ++i, ++id) p.push_back(make_decoy(id, 1, 1000000, 0, 1000, false));
    for (size_t i = KCFG[4]; i < KREAL[4]; ++i, ++id) p.push_back(make_decoy(id, 1, 1000000, 0, 1000, true));
    return p;
}

struct Session : BfsStats {
    bool abort_on_mismatch{true};
    size_t last_init_idx{SIZE_MAX};
    std::mt19937_64 rng{1};
};

bool check_start_state(Session& s)
{
    if (std::strcmp(as_cstr(cur_var(g_v.ph)), "start") != 0) return true;
    tlac_v order = cur_var(g_v.order);
    tlac_v att = cur_var(g_v.att);
    tlac_v key = cur_var(g_v.key);

    std::vector<std::string> names = to_str_vec(order);
    std::vector<NodeEvictionCandidate> cands;
    cands.reserve(names.size());

    std::map<std::string, tlac_v> att_map;
    for (size_t i = 0, alen = tlac_v_len(att); i < alen; ++i) {
        att_map[as_str(tlac_v_fcn_key(att, i))] = tlac_v_fcn_val(att, i);
    }

    for (size_t i = 0; i < names.size(); ++i) {
        tlac_v rec = att_map.at(names[i]);
        int pos = static_cast<int>(i + 1);
        cands.push_back(NodeEvictionCandidate{
            .id = pos,
            .m_connected = NodeClock::time_point{std::chrono::seconds{pos}},
            .m_min_ping_time = std::chrono::microseconds{rec_int(rec, "ping")},
            .m_last_block_time = std::chrono::seconds{rec_int(rec, "blk")},
            .m_last_tx_time = std::chrono::seconds{rec_int(rec, "tx")},
            .fRelevantServices = rec_bool(rec, "rel"),
            .m_relay_txs = rec_bool(rec, "relay"),
            .fBloomFilter = rec_bool(rec, "bloom"),
            .nKeyedNetGroup = static_cast<uint64_t>(fcn_int_at(key, rec_int(rec, "ng"))),
            .prefer_evict = rec_bool(rec, "pref"),
            .m_is_local = rec_bool(rec, "local"),
            .m_network = parse_net(as_cstr(rec_get(rec, "net"))),
            .m_noban = rec_bool(rec, "noban"),
            .m_conn_type = rec_bool(rec, "inb") ? ConnectionType::INBOUND : ConnectionType::OUTBOUND_FULL_RELAY,
        });
    }

    if (tlac_fuzz_enumerate_next() != TLAC_OK) std::abort();
    size_t ns = tlac_fuzz_next_count();
    std::set<std::string> model_res;
    for (size_t j = 0; j < ns; ++j) {
        model_res.insert(as_str(tlac_fuzz_succ_var(j, g_v.res)));
    }

    std::vector<NodeEvictionCandidate> base = pad_candidates(cands);
    auto run_one = [&](std::vector<NodeEvictionCandidate> copy) -> std::string {
        std::optional<NodeId> r = SelectNodeToEvict(std::move(copy));
        if (!r.has_value()) return "none";
        if (*r < 1 || static_cast<size_t>(*r) > names.size()) return "decoy_" + std::to_string(*r);
        return names[static_cast<size_t>(*r - 1)];
    };

    std::vector<std::string> core_results;
    core_results.push_back(run_one(base));
    std::vector<NodeEvictionCandidate> rev(base.rbegin(), base.rend());
    core_results.push_back(run_one(rev));
    std::vector<NodeEvictionCandidate> shuf = base;
    for (int t = 0; t < N_SHUFFLES; ++t) {
        std::shuffle(shuf.begin(), shuf.end(), s.rng);
        core_results.push_back(run_one(shuf));
    }

    for (const auto& cr : core_results) {
        if (model_res.find(cr) == model_res.end()) {
            if (s.mismatches < 5) {
                std::fprintf(stderr, "inbound eviction mismatch: core=%s not in model={", cr.c_str());
                bool first = true;
                for (const auto& mr : model_res) {
                    std::fprintf(stderr, "%s%s", first ? "" : ",", mr.c_str());
                    first = false;
                }
                std::fprintf(stderr, "}\n");
            }
            if (s.abort_on_mismatch) std::abort();
            return false;
        }
    }
    return true;
}

int on_bfs_reset(void* raw, size_t init_idx)
{
    auto* s = static_cast<Session*>(raw);
    if (init_idx == s->last_init_idx) return TLAC_BFS_CB_OK;
    s->last_init_idx = init_idx;
    return s->record_check(check_start_state(*s));
}

int on_bfs_step(void*, const char*, size_t, size_t)
{
    return TLAC_BFS_CB_OK;
}

int run_bfs_mode()
{
    Session s;
    s.abort_on_mismatch = false;
    return run_bfs_ctx(on_bfs_reset, on_bfs_step, s);
}

[[maybe_unused]] int run_fuzz_one(const uint8_t* data, size_t size)
{
    if (size < 1) return 0;
    uint64_t pick = 0;
    std::memcpy(&pick, data, size < sizeof(pick) ? size : sizeof(pick));
    if (tlac_fuzz_reset(pick) != TLAC_OK) return 0;
    Session s;
    s.abort_on_mismatch = true;
    check_start_state(s);
    return 0;
}

}

TLAC_DEFINE_ENTRYPOINTS(init_once, run_bfs_mode, run_fuzz_one)
