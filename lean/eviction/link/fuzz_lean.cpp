#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <node/connection_types.h>
#include <node/eviction.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <optional>
#include <vector>

void ProtectNoBanConnections(std::vector<NodeEvictionCandidate>& eviction_candidates);
void ProtectOutboundConnections(std::vector<NodeEvictionCandidate>& eviction_candidates);

extern "C" {
lean_object* initialize_eviction_Ffi(uint8_t builtin);
lean_object* lean_eviction_select(lean_object* rec);
lean_object* lean_eviction_protect_ratio(lean_object* rec);
lean_object* lean_eviction_protect_noban(lean_object* rec);
lean_object* lean_eviction_protect_outbound(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Rd;
using lean_fuzz::Wr;
using lean_fuzz::call;

bool g_cal_ignore_prefer_evict = false;
uint64_t g_total_runs = 0;
uint64_t g_select_checks = 0;
uint64_t g_tie_select_checks = 0;
uint64_t g_ratio_checks = 0;
uint64_t g_tie_ratio_checks = 0;
uint64_t g_filter_checks = 0;
constexpr uint64_t kFloorWarmup = 2000;
constexpr uint64_t kTieSelectFloorPct = 5;
constexpr uint64_t kTieRatioFloorPct = 10;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_eviction_Ffi, [] {
        g_cal_ignore_prefer_evict = lean_fuzz::cal_eq("ignore_prefer_evict");
    });
}

uint8_t encode_network(Network net)
{
    switch (net) {
    case NET_UNROUTABLE: return 0;
    case NET_IPV4: return 1;
    case NET_IPV6: return 2;
    case NET_ONION: return 3;
    case NET_I2P: return 4;
    case NET_CJDNS: return 5;
    case NET_INTERNAL: return 6;
    case NET_MAX: return 7;
    }
    return 7;
}

Network pick_network(uint8_t raw)
{
    static constexpr Network kNets[8] = {
        NET_UNROUTABLE, NET_IPV4, NET_IPV6, NET_ONION,
        NET_I2P, NET_CJDNS, NET_INTERNAL, NET_MAX,
    };
    return kNets[raw % 8];
}

uint8_t encode_conn_type(ConnectionType ct)
{
    switch (ct) {
    case ConnectionType::INBOUND: return 0;
    case ConnectionType::OUTBOUND_FULL_RELAY: return 1;
    case ConnectionType::MANUAL: return 2;
    case ConnectionType::FEELER: return 3;
    case ConnectionType::BLOCK_RELAY: return 4;
    case ConnectionType::ADDR_FETCH: return 5;
    case ConnectionType::PRIVATE_BROADCAST: return 6;
    }
    return 6;
}

ConnectionType pick_conn_type(uint8_t raw, bool bias_inbound)
{
    static constexpr ConnectionType kConns[7] = {
        ConnectionType::INBOUND,
        ConnectionType::OUTBOUND_FULL_RELAY,
        ConnectionType::MANUAL,
        ConnectionType::FEELER,
        ConnectionType::BLOCK_RELAY,
        ConnectionType::ADDR_FETCH,
        ConnectionType::PRIVATE_BROADCAST,
    };
    if (bias_inbound && (raw % 10) < 8) return ConnectionType::INBOUND;
    return kConns[raw % 7];
}

Bytes serialize_candidates(const std::vector<NodeEvictionCandidate>& cs)
{
    Wr w;
    w.u32(static_cast<uint32_t>(cs.size()));
    for (const auto& c : cs) {
        w.i64(c.id);
        w.i64(c.m_connected.time_since_epoch().count());
        w.i64(c.m_min_ping_time.count());
        w.i64(c.m_last_block_time.count());
        w.i64(c.m_last_tx_time.count());
        w.u64(c.nKeyedNetGroup);
        w.bl(c.fRelevantServices);
        w.bl(c.m_relay_txs);
        w.bl(c.fBloomFilter);
        w.bl(c.prefer_evict);
        w.bl(c.m_is_local);
        w.u8(encode_network(c.m_network));
        w.bl(c.m_noban);
        w.u8(encode_conn_type(c.m_conn_type));
    }
    return w.b;
}

int64_t pick_time_value(FuzzIn& in, bool distinct_hint, size_t idx)
{
    uint8_t mode = in.u8() % 5;
    if (distinct_hint) {
        int64_t base = static_cast<int64_t>(in.u32() % 1000000U) - 500000;
        return base * 512 + static_cast<int64_t>(idx);
    }
    if (mode == 0) return 0;
    if (mode == 1) return static_cast<int64_t>(in.u8() % 8);
    if (mode == 2) return static_cast<int64_t>(in.u8()) - 128;
    if (mode == 3) return static_cast<int64_t>(in.u32() % 1000U);
    return in.i64();
}

std::vector<NodeEvictionCandidate> build_candidates(FuzzIn& in, uint8_t profile)
{
    size_t count = 0;
    uint8_t sz_bucket = in.u8() % 4;
    if (sz_bucket == 0) count = in.u8() % 12;
    else if (sz_bucket == 1) count = in.u8() % 45;
    else if (sz_bucket == 2) count = in.u8() % 130;
    else count = in.u8() % 251;

    std::vector<NodeEvictionCandidate> cs;
    cs.reserve(count);

    if (profile == 4 || profile == 5) {
        size_t pcount = (profile == 4) ? (16 + (in.u8() % 25)) : (18 + (in.u8() % 18));
        uint8_t sub = in.u8();
        bool all_relay = (profile == 5) ? ((sub & 1U) == 0) : ((sub & 3U) == 0);
        bool tie_tx = (sub & 4U) == 0;
        bool tie_blk = (sub & 8U) == 0;
        bool shared_ng = (sub & 16U) != 0;
        uint64_t hot_ng = static_cast<uint64_t>(in.u32()) * 512ULL + 1ULL;
        cs.reserve(pcount);
        for (size_t i = 0; i < pcount; ++i) {
            uint8_t f1 = in.u8();
            uint8_t f2 = in.u8();
            int64_t connected = static_cast<int64_t>(in.u32() % 100000U) * 512 + static_cast<int64_t>(i);
            int64_t min_ping = static_cast<int64_t>(in.u32() % 100000U) * 512 + static_cast<int64_t>(i);
            int64_t last_blk = tie_blk ? static_cast<int64_t>(f2 & 1U) : static_cast<int64_t>(in.u8() % 6);
            int64_t last_tx = tie_tx ? 0 : static_cast<int64_t>(f2 & 1U);
            uint64_t ng = (shared_ng && ((f1 & 64U) != 0))
                ? hot_ng
                : (static_cast<uint64_t>(in.u32() % 50000U) * 512ULL + static_cast<uint64_t>(i) + 2ULL);
            Network net = pick_network(f2 >> 1);
            bool is_local = ((f1 & 16U) != 0);
            if ((f2 & 128U) != 0) {
                is_local = true;
                net = NET_ONION;
            }
            bool relay_tx = all_relay ? true : ((f1 & 2U) != 0);
            cs.push_back(NodeEvictionCandidate{
                .id = static_cast<int64_t>(i + 1),
                .m_connected = NodeClock::time_point{NodeClock::duration{connected}},
                .m_min_ping_time = NodeClock::duration{min_ping},
                .m_last_block_time = std::chrono::seconds{last_blk},
                .m_last_tx_time = std::chrono::seconds{last_tx},
                .fRelevantServices = (f1 & 1U) != 0,
                .m_relay_txs = relay_tx,
                .fBloomFilter = ((f1 ^ static_cast<uint8_t>(i << 2)) & 4U) != 0,
                .nKeyedNetGroup = ng,
                .prefer_evict = (f1 & 8U) != 0,
                .m_is_local = is_local,
                .m_network = net,
                .m_noban = false,
                .m_conn_type = ConnectionType::INBOUND,
            });
        }
        return cs;
    }

    bool distinct_keys = (profile == 1);
    bool bias_inbound = (profile != 3);
    uint64_t ng_mod = 1 + static_cast<uint64_t>(in.u8() % 20);
    int64_t id_base = (in.u8() % 3 == 0) ? in.i64() : 0;

    for (size_t i = 0; i < count; ++i) {
        uint8_t flags = in.u8();
        uint8_t flags2 = in.u8();
        NodeId id = (id_base <= INT64_MAX - static_cast<int64_t>(count))
            ? (id_base + static_cast<int64_t>(i))
            : static_cast<int64_t>(i);
        int64_t connected = pick_time_value(in, distinct_keys, i);
        int64_t min_ping = distinct_keys
            ? (static_cast<int64_t>(in.u32() % 100000U) * 512 + static_cast<int64_t>(i))
            : pick_time_value(in, false, i);
        int64_t last_blk = pick_time_value(in, false, i);
        int64_t last_tx = pick_time_value(in, false, i);
        uint64_t ng = distinct_keys
            ? (static_cast<uint64_t>(in.u32() % 50000U) * 512ULL + static_cast<uint64_t>(i))
            : ((flags2 & 1U) ? (static_cast<uint64_t>(in.u8()) % ng_mod) : in.u64());
        Network net = pick_network(flags2 >> 1);
        bool is_local = ((flags & 16U) != 0);
        if (profile != 2 && is_local && (net == NET_ONION || net == NET_I2P || net == NET_CJDNS)) {
            if ((flags2 & 64U) == 0) net = NET_IPV4;
        }
        bool noban = bias_inbound ? ((flags2 % 11) == 0) : ((flags & 32U) != 0);
        ConnectionType ct = pick_conn_type(in.u8(), bias_inbound);

        cs.push_back(NodeEvictionCandidate{
            .id = id,
            .m_connected = NodeClock::time_point{NodeClock::duration{connected}},
            .m_min_ping_time = NodeClock::duration{min_ping},
            .m_last_block_time = std::chrono::seconds{last_blk},
            .m_last_tx_time = std::chrono::seconds{last_tx},
            .fRelevantServices = (flags & 1U) != 0,
            .m_relay_txs = (flags & 2U) != 0,
            .fBloomFilter = (flags & 4U) != 0,
            .nKeyedNetGroup = ng,
            .prefer_evict = (flags & 8U) != 0,
            .m_is_local = is_local,
            .m_network = net,
            .m_noban = noban,
            .m_conn_type = ct,
        });
    }
    return cs;
}

void check_select_diff(const std::vector<NodeEvictionCandidate>& cs, const Bytes& payload)
{
    std::vector<NodeEvictionCandidate> core_in = cs;
    if (g_cal_ignore_prefer_evict) {
        for (auto& c : core_in) c.prefer_evict = false;
    }
    std::optional<NodeId> core_res = SelectNodeToEvict(std::move(core_in));

    Bytes lean_out = call(lean_eviction_select, payload);
    if (lean_out.size() != 10) {
        std::fprintf(stderr, "invalid lean_eviction_select output size=%zu\n", lean_out.size());
        std::abort();
    }
    Rd rd{lean_out};
    bool tie_sensitive = rd.u8() != 0;
    bool lean_has = rd.u8() != 0;
    NodeId lean_id = rd.i64();

    ++g_select_checks;
    if (tie_sensitive) ++g_tie_select_checks;
    if (core_res.has_value() != lean_has || (lean_has && *core_res != lean_id)) {
        std::fprintf(stderr,
                     "SELECT MISMATCH (n=%zu): core_has=%d core_id=%lld lean_has=%d lean_id=%lld tie=%d\n",
                     cs.size(),
                     core_res.has_value() ? 1 : 0,
                     core_res.has_value() ? static_cast<long long>(*core_res) : 0LL,
                     lean_has ? 1 : 0,
                     static_cast<long long>(lean_id),
                     tie_sensitive ? 1 : 0);
        std::abort();
    }
}

void check_ratio_diff(const std::vector<NodeEvictionCandidate>& cs, const Bytes& payload)
{
    std::vector<NodeEvictionCandidate> core_v = cs;
    ProtectEvictionCandidatesByRatio(core_v);

    Bytes lean_out = call(lean_eviction_protect_ratio, payload);
    if (lean_out.size() < 5) {
        std::fprintf(stderr, "invalid lean_eviction_protect_ratio output size=%zu\n", lean_out.size());
        std::abort();
    }
    Rd rd{lean_out};
    bool tie_sensitive = rd.u8() != 0;
    uint32_t lean_cnt = rd.u32();
    if (lean_out.size() != 5 + static_cast<size_t>(lean_cnt) * 8) {
        std::fprintf(stderr, "truncated lean_eviction_protect_ratio output\n");
        std::abort();
    }
    ++g_ratio_checks;
    if (tie_sensitive) ++g_tie_ratio_checks;
    if (core_v.size() != lean_cnt) {
        std::fprintf(stderr, "RATIO LENGTH MISMATCH: n=%zu core=%zu lean=%u\n", cs.size(), core_v.size(), lean_cnt);
        std::abort();
    }
    for (size_t i = 0; i < core_v.size(); ++i) {
        NodeId lean_id = rd.i64();
        if (core_v[i].id != lean_id) {
            std::fprintf(stderr, "RATIO MISMATCH at %zu: n=%zu core=%lld lean=%lld tie=%d\n", i, cs.size(),
                         static_cast<long long>(core_v[i].id), static_cast<long long>(lean_id), tie_sensitive ? 1 : 0);
            std::abort();
        }
    }
}

void check_floors()
{
    if (g_select_checks < kFloorWarmup || g_ratio_checks < kFloorWarmup) return;
    if (g_tie_select_checks * 100 < g_select_checks * kTieSelectFloorPct ||
        g_tie_ratio_checks * 100 < g_ratio_checks * kTieRatioFloorPct) {
        std::fprintf(stderr,
                     "COVERAGE FLOOR: select=%llu tie_select=%llu ratio=%llu tie_ratio=%llu\n",
                     static_cast<unsigned long long>(g_select_checks),
                     static_cast<unsigned long long>(g_tie_select_checks),
                     static_cast<unsigned long long>(g_ratio_checks),
                     static_cast<unsigned long long>(g_tie_ratio_checks));
        std::abort();
    }
}

void check_filter_diff(const std::vector<NodeEvictionCandidate>& cs, const Bytes& payload)
{
    ++g_filter_checks;
    std::vector<NodeEvictionCandidate> core_nb = cs;
    ProtectNoBanConnections(core_nb);
    Bytes lean_nb = call(lean_eviction_protect_noban, payload);
    Rd rd_nb{lean_nb};
    uint32_t cnt_nb = rd_nb.u32();
    if (cnt_nb != core_nb.size()) {
        std::fprintf(stderr, "NOBAN LEN MISMATCH: core=%zu lean=%u\n", core_nb.size(), cnt_nb);
        std::abort();
    }
    for (size_t i = 0; i < core_nb.size(); ++i) {
        if (core_nb[i].id != rd_nb.i64()) {
            std::fprintf(stderr, "NOBAN ID MISMATCH at %zu\n", i);
            std::abort();
        }
    }

    std::vector<NodeEvictionCandidate> core_ob = cs;
    ProtectOutboundConnections(core_ob);
    Bytes lean_ob = call(lean_eviction_protect_outbound, payload);
    Rd rd_ob{lean_ob};
    uint32_t cnt_ob = rd_ob.u32();
    if (cnt_ob != core_ob.size()) {
        std::fprintf(stderr, "OUTBOUND LEN MISMATCH: core=%zu lean=%u\n", core_ob.size(), cnt_ob);
        std::abort();
    }
    for (size_t i = 0; i < core_ob.size(); ++i) {
        if (core_ob[i].id != rd_ob.i64()) {
            std::fprintf(stderr, "OUTBOUND ID MISMATCH at %zu\n", i);
            std::abort();
        }
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    FuzzIn in{data, size, 0};
    uint8_t profile = in.u8() % 6;
    std::vector<NodeEvictionCandidate> cs = build_candidates(in, profile);
    Bytes payload = serialize_candidates(cs);

    if (profile == 0 || profile == 1 || profile == 4) {
        check_select_diff(cs, payload);
    } else if (profile == 2) {
        check_ratio_diff(cs, payload);
    } else if (profile == 5) {
        check_select_diff(cs, payload);
        check_ratio_diff(cs, payload);
    } else {
        check_filter_diff(cs, payload);
        check_select_diff(cs, payload);
    }

    ++g_total_runs;
    if ((g_total_runs % 1000ULL) == 0ULL) {
        check_floors();
    }
    return 0;
}
