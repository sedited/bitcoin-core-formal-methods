#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <net.h>
#include <netaddress.h>
#include <primitives/block.h>
#include <protocol.h>
#include <serialize.h>
#include <streams.h>
#include <uint256.h>
#include <util/time.h>

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ios>
#include <limits>
#include <span>
#include <string>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_net__ser_NetSer_Ffi(uint8_t builtin);
lean_object* lean_net_ser_netaddr_v2(lean_object* rec);
lean_object* lean_net_ser_service_addr(lean_object* rec);
lean_object* lean_net_ser_msg_header_inv(lean_object* rec);
lean_object* lean_net_ser_block_locator(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

static constexpr size_t kMaxAddrV2Size = 512;
static constexpr size_t kMaxLocatorSz = 101;

int g_forced_mode = -1;
bool g_cal_netaddr_drop_rfc3849 = false;
bool g_cal_addr_v1_instead_v2 = false;
bool g_cal_msghdr_skip_cmd_chk = false;
bool g_cal_locator_bad_max_sz = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_net__ser_NetSer_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"netaddr_v2", "service_addr", "msg_header_inv", "block_locator"});
        g_cal_netaddr_drop_rfc3849 = lean_fuzz::cal_eq("netaddr_drop_rfc3849");
        g_cal_addr_v1_instead_v2 = lean_fuzz::cal_eq("addr_v1_instead_v2");
        g_cal_msghdr_skip_cmd_chk = lean_fuzz::cal_eq("msghdr_skip_cmd_chk");
        g_cal_locator_bad_max_sz = lean_fuzz::cal_eq("locator_bad_max_sz");
    });
}

struct Wr : lean_fuzz::Wr {
    void lenStream(const DataStream& ds)
    {
        lenBytes(reinterpret_cast<const uint8_t*>(ds.data()), ds.size());
    }
};

Bytes ds_to_bytes(const DataStream& ds)
{
    const auto* p = reinterpret_cast<const uint8_t*>(ds.data());
    return Bytes(p, p + ds.size());
}

struct InspectNetAddr : public CNetAddr {
    InspectNetAddr() = default;
    explicit InspectNetAddr(const CNetAddr& a) : CNetAddr(a) {}

    static InspectNetAddr make(Network net, const Bytes& raw)
    {
        InspectNetAddr a;
        a.m_net = net;
        a.m_addr.assign(raw.begin(), raw.end());
        return a;
    }

    Network raw_net() const { return m_net; }
    Bytes raw_addr() const { return Bytes(m_addr.begin(), m_addr.end()); }
};

bool has_prefix(const Bytes& bs, std::span<const uint8_t> pref)
{
    return bs.size() >= pref.size() && std::equal(pref.begin(), pref.end(), bs.begin());
}

void write_netaddr_input(Wr& w, const CNetAddr& a)
{
    InspectNetAddr ia(a);
    w.u8(static_cast<uint8_t>(ia.raw_net()));
    w.lenBytes(ia.raw_addr());
}

void write_netaddr_core_full(Wr& w, const CNetAddr& a)
{
    InspectNetAddr ia(a);
    DataStream ds_v1;
    ds_v1 << CNetAddr::V1(a);
    DataStream ds_v2;
    ds_v2 << CNetAddr::V2(a);
    Bytes v2_bytes = ds_to_bytes(ds_v2);
    uint8_t bip155_id = v2_bytes.empty() ? 0 : v2_bytes[0];

    w.u8(static_cast<uint8_t>(ia.raw_net()));
    w.lenBytes(ia.raw_addr());
    w.bl(a.IsValid());
    w.bl(a.IsAddrV1Compatible());
    w.bl(g_cal_netaddr_drop_rfc3849 ? false : a.IsRFC3849());
    w.bl(a.IsRFC9637());
    w.u8(bip155_id);
    w.lenStream(ds_v1);
    w.lenBytes(v2_bytes);
}

CNetAddr make_well_formed_netaddr(Network net, Bytes raw)
{
    switch (net) {
    case NET_IPV4:
        raw.resize(ADDR_IPV4_SIZE, 0);
        return InspectNetAddr::make(NET_IPV4, raw);
    case NET_IPV6:
        raw.resize(ADDR_IPV6_SIZE, 0);
        if (has_prefix(raw, IPV4_IN_IPV6_PREFIX) ||
            has_prefix(raw, TORV2_IN_IPV6_PREFIX) ||
            has_prefix(raw, INTERNAL_IN_IPV6_PREFIX)) {
            raw[0] = 0x20;
            raw[1] = 0x01;
        }
        return InspectNetAddr::make(NET_IPV6, raw);
    case NET_ONION:
        raw.resize(ADDR_TORV3_SIZE, 0);
        return InspectNetAddr::make(NET_ONION, raw);
    case NET_I2P:
        raw.resize(ADDR_I2P_SIZE, 0);
        return InspectNetAddr::make(NET_I2P, raw);
    case NET_CJDNS:
        raw.resize(ADDR_CJDNS_SIZE, 0);
        return InspectNetAddr::make(NET_CJDNS, raw);
    case NET_INTERNAL:
        raw.resize(ADDR_INTERNAL_SIZE, 0);
        return InspectNetAddr::make(NET_INTERNAL, raw);
    default:
        return CNetAddr{};
    }
}

CNetAddr fuzz_well_formed_netaddr(FuzzIn& in)
{
    static const Network kNets[] = {
        NET_IPV4, NET_IPV6, NET_ONION, NET_I2P, NET_CJDNS, NET_INTERNAL,
    };
    Network net = kNets[in.u8() % 6];
    switch (net) {
    case NET_IPV4: {
        uint8_t sel = in.u8() % 8;
        if (sel == 0) return make_well_formed_netaddr(NET_IPV4, {0, 0, 0, 0});
        if (sel == 1) return make_well_formed_netaddr(NET_IPV4, {255, 255, 255, 255});
        return make_well_formed_netaddr(NET_IPV4, in.exact(ADDR_IPV4_SIZE));
    }
    case NET_IPV6: {
        uint8_t sel = in.u8() % 8;
        if (sel == 0) return CNetAddr{};
        if (sel == 1) {
            Bytes b = in.exact(ADDR_IPV6_SIZE);
            b[0] = 0x20; b[1] = 0x01; b[2] = 0x0D; b[3] = 0xB8;
            return make_well_formed_netaddr(NET_IPV6, b);
        }
        if (sel == 2) {
            Bytes b = in.exact(ADDR_IPV6_SIZE);
            b[0] = 0x3F; b[1] = 0xFF; b[2] = static_cast<uint8_t>(in.u8() & 0x1F);
            return make_well_formed_netaddr(NET_IPV6, b);
        }
        return make_well_formed_netaddr(NET_IPV6, in.exact(ADDR_IPV6_SIZE));
    }
    case NET_ONION:
        return make_well_formed_netaddr(NET_ONION, in.exact(ADDR_TORV3_SIZE));
    case NET_I2P:
        return make_well_formed_netaddr(NET_I2P, in.exact(ADDR_I2P_SIZE));
    case NET_CJDNS: {
        Bytes b = in.exact(ADDR_CJDNS_SIZE);
        if (in.bit()) b[0] = CJDNS_PREFIX;
        return make_well_formed_netaddr(NET_CJDNS, b);
    }
    case NET_INTERNAL:
        return make_well_formed_netaddr(NET_INTERNAL, in.exact(ADDR_INTERNAL_SIZE));
    default:
        return CNetAddr{};
    }
}

Bytes build_v2_wire(uint8_t net_id, uint64_t declared_len, const Bytes& payload, const Bytes& tail = {})
{
    DataStream ds;
    ds << net_id;
    WriteCompactSize(ds, declared_len);
    Bytes out = ds_to_bytes(ds);
    out.insert(out.end(), payload.begin(), payload.end());
    out.insert(out.end(), tail.begin(), tail.end());
    return out;
}

void check_netaddr_struct(const CNetAddr& a)
{
    Wr rec;
    rec.u8(0);
    write_netaddr_input(rec, a);

    Wr core;
    write_netaddr_core_full(core, a);

    check_eq("netaddr_v2(struct)", core.b, call(lean_net_ser_netaddr_v2, rec));
}

void check_netaddr_v1_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(1);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CNetAddr a;
        ds >> CNetAddr::V1(a);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        write_netaddr_core_full(core, a);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("netaddr_v2(v1_wire)", core.b, call(lean_net_ser_netaddr_v2, rec));
}

void check_netaddr_v2_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(2);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CNetAddr a;
        ds >> CNetAddr::V2(a);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        write_netaddr_core_full(core, a);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("netaddr_v2(v2_wire)", core.b, call(lean_net_ser_netaddr_v2, rec));
}

void run_netaddr_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    std::vector<CNetAddr> addrs;
    addrs.push_back(CNetAddr{});
    addrs.push_back(make_well_formed_netaddr(NET_IPV4, {0, 0, 0, 0}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV4, {0, 0, 0, 1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV4, {1, 2, 3, 4}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV4, {255, 255, 255, 254}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV4, {255, 255, 255, 255}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {1,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x20,0x01,0x0D,0xB8, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x21,0x01,0x0D,0xB8, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x20,0x02,0x0D,0xB8, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x20,0x01,0x0E,0xB8, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x20,0x01,0x0D,0xB9, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3F,0xFF,0x00,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3F,0xFF,0x0F,0xFF, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3F,0xFF,0x10,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3F,0xFF,0xF0,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3E,0xFF,0x00,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_IPV6, {0x3F,0xFE,0x00,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1}));
    addrs.push_back(make_well_formed_netaddr(NET_ONION, Bytes(ADDR_TORV3_SIZE, 0x42)));
    addrs.push_back(make_well_formed_netaddr(NET_I2P, Bytes(ADDR_I2P_SIZE, 0x77)));
    {
        Bytes cjdns_ok(ADDR_CJDNS_SIZE, 0x11);
        cjdns_ok[0] = CJDNS_PREFIX;
        addrs.push_back(make_well_formed_netaddr(NET_CJDNS, cjdns_ok));
        Bytes cjdns_bad1(ADDR_CJDNS_SIZE, 0x11);
        cjdns_bad1[0] = 0xFB;
        addrs.push_back(make_well_formed_netaddr(NET_CJDNS, cjdns_bad1));
        Bytes cjdns_bad2(ADDR_CJDNS_SIZE, 0x11);
        cjdns_bad2[0] = 0xFD;
        addrs.push_back(make_well_formed_netaddr(NET_CJDNS, cjdns_bad2));
        Bytes cjdns_doc = {0x20,0x01,0x0D,0xB8, 0,0,0,0, 0,0,0,0, 0,0,0,1};
        addrs.push_back(make_well_formed_netaddr(NET_CJDNS, cjdns_doc));
        Bytes cjdns_doc2 = {0x3F,0xFF,0x00,0x00, 0,0,0,0, 0,0,0,0, 0,0,0,1};
        addrs.push_back(make_well_formed_netaddr(NET_CJDNS, cjdns_doc2));
    }
    addrs.push_back(make_well_formed_netaddr(NET_INTERNAL, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}));

    for (const auto& a : addrs) {
        check_netaddr_struct(a);
        DataStream ds1, ds2;
        ds1 << CNetAddr::V1(a);
        ds2 << CNetAddr::V2(a);
        check_netaddr_v1_wire(ds_to_bytes(ds1));
        check_netaddr_v2_wire(ds_to_bytes(ds2));
    }

    static const uint8_t kNetIds[] = {0, 1, 2, 3, 4, 5, 6, 7, 255};
    static const size_t kLens[] = {0, 3, 4, 5, 10, 15, 16, 17, 31, 32, 33, 512, 513};
    for (uint8_t nid : kNetIds) {
        for (size_t len : kLens) {
            Bytes payload(len, static_cast<uint8_t>(0xA0 + nid));
            if (len > 0 && nid == 6) payload[0] = CJDNS_PREFIX;
            check_netaddr_v2_wire(build_v2_wire(nid, len, payload, {0xDE, 0xAD}));
            if (len > 0 && len <= 33) {
                Bytes short_payload(len - 1, 0x55);
                check_netaddr_v2_wire(build_v2_wire(nid, len, short_payload));
            }
        }
    }

    auto check_ipv6_prefixed = [](const Bytes& raw16) {
        check_netaddr_v1_wire(raw16);
        Bytes v1_tail = raw16;
        v1_tail.push_back(0x99);
        check_netaddr_v1_wire(v1_tail);
        check_netaddr_v2_wire(build_v2_wire(CNetAddr::BIP155Network::IPV6, 16, raw16, {0x77}));
    };

    {
        Bytes b(IPV4_IN_IPV6_PREFIX.begin(), IPV4_IN_IPV6_PREFIX.end());
        b.insert(b.end(), {10, 20, 30, 40});
        check_ipv6_prefixed(b);
        for (size_t i = 0; i < IPV4_IN_IPV6_PREFIX.size(); ++i) {
            Bytes m = b;
            m[i] ^= 0x01;
            check_ipv6_prefixed(m);
        }
    }
    {
        Bytes b(TORV2_IN_IPV6_PREFIX.begin(), TORV2_IN_IPV6_PREFIX.end());
        b.insert(b.end(), {1, 2, 3, 4, 5, 6, 7, 8, 9, 10});
        check_ipv6_prefixed(b);
        for (size_t i = 0; i < TORV2_IN_IPV6_PREFIX.size(); ++i) {
            Bytes m = b;
            m[i] ^= 0x01;
            check_ipv6_prefixed(m);
        }
    }
    {
        Bytes b(INTERNAL_IN_IPV6_PREFIX.begin(), INTERNAL_IN_IPV6_PREFIX.end());
        b.insert(b.end(), {11, 22, 33, 44, 55, 66, 77, 88, 99, 111});
        check_ipv6_prefixed(b);
        for (size_t i = 0; i < INTERNAL_IN_IPV6_PREFIX.size(); ++i) {
            Bytes m = b;
            m[i] ^= 0x01;
            check_ipv6_prefixed(m);
        }
    }

    check_netaddr_v1_wire({});
    check_netaddr_v1_wire(Bytes(15, 0x01));
    check_netaddr_v2_wire({});
    check_netaddr_v2_wire({1});
    check_netaddr_v2_wire({1, 253, 4, 0, 1, 2, 3, 4});
}

void fuzz_netaddr_v2(FuzzIn& in)
{
    if (!g_cal_netaddr_drop_rfc3849) run_netaddr_boundaries_once();
    uint8_t kind = in.u8() % 5;
    if (kind == 0) {
        CNetAddr a = fuzz_well_formed_netaddr(in);
        check_netaddr_struct(a);
        DataStream ds1, ds2;
        ds1 << CNetAddr::V1(a);
        ds2 << CNetAddr::V2(a);
        Bytes tail = in.exact(in.u8() % 4);
        Bytes w1 = ds_to_bytes(ds1);
        w1.insert(w1.end(), tail.begin(), tail.end());
        Bytes w2 = ds_to_bytes(ds2);
        w2.insert(w2.end(), tail.begin(), tail.end());
        check_netaddr_v1_wire(w1);
        check_netaddr_v2_wire(w2);
    } else if (kind == 1) {
        uint8_t nid = (in.u8() & 1) ? static_cast<uint8_t>(in.u8() % 9) : in.u8();
        static const size_t kPickLens[] = {0, 4, 10, 16, 32, 33, 252, 253, 512, 513};
        size_t len = (in.u8() % 3 == 0) ? kPickLens[in.u8() % 10] : (in.u16() % 520);
        size_t actual = (in.u8() % 8 == 0 && len > 0) ? (len - 1) : len;
        Bytes payload = in.exact(std::min(actual, size_t{520}));
        Bytes tail = in.exact(in.u8() % 4);
        check_netaddr_v2_wire(build_v2_wire(nid, len, payload, tail));
    } else if (kind == 2) {
        uint8_t pkind = in.u8() % 4;
        Bytes w;
        if (pkind == 0) {
            w.assign(IPV4_IN_IPV6_PREFIX.begin(), IPV4_IN_IPV6_PREFIX.end());
            Bytes r = in.exact(4);
            w.insert(w.end(), r.begin(), r.end());
        } else if (pkind == 1) {
            w.assign(TORV2_IN_IPV6_PREFIX.begin(), TORV2_IN_IPV6_PREFIX.end());
            Bytes r = in.exact(10);
            w.insert(w.end(), r.begin(), r.end());
        } else if (pkind == 2) {
            w.assign(INTERNAL_IN_IPV6_PREFIX.begin(), INTERNAL_IN_IPV6_PREFIX.end());
            Bytes r = in.exact(10);
            w.insert(w.end(), r.begin(), r.end());
        } else {
            w = in.exact(in.u8() % 24);
        }
        check_netaddr_v1_wire(w);
        if (w.size() == 16) {
            check_netaddr_v2_wire(build_v2_wire(CNetAddr::BIP155Network::IPV6, 16, w));
        }
    } else if (kind == 3) {
        Bytes raw = in.rest_capped(64);
        check_netaddr_v1_wire(raw);
    } else {
        Bytes raw = in.rest_capped(600);
        check_netaddr_v2_wire(raw);
    }
}

void check_service_struct(const CService& svc)
{
    Wr rec;
    rec.u8(0);
    write_netaddr_input(rec, svc);
    rec.u16(svc.GetPort());

    Wr core;
    DataStream ds1, ds2;
    ds1 << CNetAddr::V1(svc);
    ds2 << CNetAddr::V2(svc);
    core.lenStream(ds1);
    core.lenStream(ds2);

    check_eq("service_addr(svc_struct)", core.b, call(lean_net_ser_service_addr, rec));
}

void check_service_wire(const Bytes& wire, bool v2)
{
    Wr rec;
    rec.u8(1);
    rec.bl(v2);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CService svc;
        if (v2) ds >> CNetAddr::V2(svc);
        else ds >> CNetAddr::V1(svc);
        InspectNetAddr ia(svc);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u8(static_cast<uint8_t>(ia.raw_net()));
        core.lenBytes(ia.raw_addr());
        core.u16(svc.GetPort());
        DataStream ds1, ds2;
        ds1 << CNetAddr::V1(svc);
        ds2 << CNetAddr::V2(svc);
        core.lenStream(ds1);
        core.lenStream(ds2);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("service_addr(svc_wire)", core.b, call(lean_net_ser_service_addr, rec));
}

Bytes serialize_core_address(const CAddress& addr, bool v2, bool with_time)
{
    DataStream ds;
    if (with_time) {
        if (v2) ds << CAddress::V2_NETWORK(addr);
        else ds << CAddress::V1_NETWORK(addr);
    } else {
        if (v2) {
            uint64_t svc_tmp = addr.nServices;
            ds << Using<CompactSizeFormatter<false>>(svc_tmp);
            ds << CNetAddr::V2(static_cast<const CService&>(addr));
        } else {
            uint64_t svc_tmp = addr.nServices;
            ds << Using<CustomUintFormatter<8>>(svc_tmp);
            ds << CNetAddr::V1(static_cast<const CService&>(addr));
        }
    }
    return ds_to_bytes(ds);
}

void check_address_struct(const CAddress& addr, bool v2, bool with_time)
{
    Wr rec;
    rec.u8(2);
    write_netaddr_input(rec, addr);
    rec.u16(addr.GetPort());
    rec.u64(static_cast<uint64_t>(addr.nServices));
    rec.u32(static_cast<uint32_t>(std::chrono::duration_cast<std::chrono::seconds>(addr.nTime.time_since_epoch()).count()));
    rec.bl(v2);
    rec.bl(with_time);

    Wr core;
    core.lenBytes(serialize_core_address(addr, g_cal_addr_v1_instead_v2 ? false : v2, with_time));

    check_eq("service_addr(addr_struct)", core.b, call(lean_net_ser_service_addr, rec));
}

void check_address_wire(const Bytes& wire, bool v2, bool with_time)
{
    Wr rec;
    rec.u8(3);
    rec.bl(v2);
    rec.bl(with_time);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CAddress addr;
        addr.nTime = NodeSeconds{std::chrono::seconds{0}};
        if (with_time) {
            if (v2) ds >> CAddress::V2_NETWORK(addr);
            else ds >> CAddress::V1_NETWORK(addr);
        } else {
            uint64_t svc_tmp = 0;
            if (v2) {
                ds >> Using<CompactSizeFormatter<false>>(svc_tmp);
                addr.nServices = static_cast<ServiceFlags>(svc_tmp);
                ds >> CNetAddr::V2(static_cast<CService&>(addr));
            } else {
                ds >> Using<CustomUintFormatter<8>>(svc_tmp);
                addr.nServices = static_cast<ServiceFlags>(svc_tmp);
                ds >> CNetAddr::V1(static_cast<CService&>(addr));
            }
        }
        InspectNetAddr ia(addr);
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u8(static_cast<uint8_t>(ia.raw_net()));
        core.lenBytes(ia.raw_addr());
        core.u16(addr.GetPort());
        core.u64(static_cast<uint64_t>(addr.nServices));
        core.u32(static_cast<uint32_t>(std::chrono::duration_cast<std::chrono::seconds>(addr.nTime.time_since_epoch()).count()));
        core.lenBytes(serialize_core_address(addr, v2, with_time));
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("service_addr(addr_wire)", core.b, call(lean_net_ser_service_addr, rec));
}

void run_service_addr_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const uint16_t kPorts[] = {0, 1, 0x00ff, 0x0102, 8333, 0xff00, 0xffff};
    static const uint64_t kServices[] = {
        0ULL, 1ULL, 252ULL, 253ULL, 0xffffULL, 0x10000ULL,
        static_cast<uint64_t>(MAX_SIZE + 1), 0xffffffffULL,
        0x100000000ULL, std::numeric_limits<uint64_t>::max(),
    };
    static const uint32_t kTimes[] = {0U, 1U, 100000000U, 0x12345678U, 0xffffffffU};

    const std::vector<CNetAddr> net_addrs = {
        make_well_formed_netaddr(NET_IPV4, {127, 0, 0, 1}),
        make_well_formed_netaddr(NET_IPV6, {0x20, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}),
        make_well_formed_netaddr(NET_ONION, Bytes(ADDR_TORV3_SIZE, 0x33)),
        make_well_formed_netaddr(NET_I2P, Bytes(ADDR_I2P_SIZE, 0x55)),
        make_well_formed_netaddr(NET_CJDNS, {0xFC, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}),
        make_well_formed_netaddr(NET_INTERNAL, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}),
    };

    for (size_t i = 0; i < net_addrs.size(); ++i) {
        uint16_t port = kPorts[i % std::size(kPorts)];
        CService svc(net_addrs[i], port);
        check_service_struct(svc);
        DataStream ds1, ds2;
        ds1 << CNetAddr::V1(svc);
        ds2 << CNetAddr::V2(svc);
        check_service_wire(ds_to_bytes(ds1), false);
        check_service_wire(ds_to_bytes(ds2), true);
        Bytes t1 = ds_to_bytes(ds1);
        t1.pop_back();
        check_service_wire(t1, false);
        Bytes t2 = ds_to_bytes(ds2);
        t2.pop_back();
        check_service_wire(t2, true);
    }

    for (uint64_t sf : kServices) {
        CService svc(net_addrs[0], 8333);
        CAddress addr(svc, static_cast<ServiceFlags>(sf), NodeSeconds{std::chrono::seconds{kTimes[sf % std::size(kTimes)]}});
        for (bool v2 : {false, true}) {
            for (bool wt : {false, true}) {
                check_address_struct(addr, v2, wt);
                Bytes w = serialize_core_address(addr, v2, wt);
                check_address_wire(w, v2, wt);
                if (!w.empty()) {
                    w.pop_back();
                    check_address_wire(w, v2, wt);
                }
            }
        }
    }

    for (size_t i = 0; i < net_addrs.size(); ++i) {
        CService svc(net_addrs[i], kPorts[(i + 2) % std::size(kPorts)]);
        CAddress addr(svc, static_cast<ServiceFlags>(NODE_NETWORK | NODE_WITNESS), NodeSeconds{std::chrono::seconds{1700000000U + i}});
        for (bool v2 : {false, true}) {
            for (bool wt : {false, true}) {
                check_address_struct(addr, v2, wt);
                check_address_wire(serialize_core_address(addr, v2, wt), v2, wt);
            }
        }
    }
}

void fuzz_service_addr(FuzzIn& in)
{
    if (!g_cal_addr_v1_instead_v2) run_service_addr_boundaries_once();
    uint8_t kind = in.u8() % 5;
    if (kind == 0) {
        CService svc(fuzz_well_formed_netaddr(in), in.u16());
        check_service_struct(svc);
        DataStream ds1, ds2;
        ds1 << CNetAddr::V1(svc);
        ds2 << CNetAddr::V2(svc);
        Bytes tail = in.exact(in.u8() % 4);
        Bytes w1 = ds_to_bytes(ds1);
        w1.insert(w1.end(), tail.begin(), tail.end());
        Bytes w2 = ds_to_bytes(ds2);
        w2.insert(w2.end(), tail.begin(), tail.end());
        check_service_wire(w1, false);
        check_service_wire(w2, true);
    } else if (kind == 1) {
        CService svc(fuzz_well_formed_netaddr(in), in.u16());
        uint64_t sf = in.bit() ? in.u64() : (static_cast<uint64_t>(in.u16()) + 250);
        uint32_t t = in.u32();
        CAddress addr(svc, static_cast<ServiceFlags>(sf), NodeSeconds{std::chrono::seconds{t}});
        for (bool v2 : {false, true}) {
            for (bool wt : {false, true}) {
                check_address_struct(addr, v2, wt);
                Bytes w = serialize_core_address(addr, v2, wt);
                if (in.bit()) {
                    Bytes tail = in.exact(in.u8() % 4);
                    w.insert(w.end(), tail.begin(), tail.end());
                }
                check_address_wire(w, v2, wt);
            }
        }
    } else if (kind == 2) {
        bool v2 = in.bit();
        Bytes raw = in.rest_capped(128);
        check_service_wire(raw, v2);
    } else if (kind == 3) {
        bool v2 = in.bit();
        bool wt = in.bit();
        Bytes raw = in.rest_capped(600);
        check_address_wire(raw, v2, wt);
    } else {
        CService svc(fuzz_well_formed_netaddr(in), in.u16());
        CAddress addr(svc, static_cast<ServiceFlags>(in.u64()), NodeSeconds{std::chrono::seconds{in.u32()}});
        bool v2 = in.bit();
        bool wt = in.bit();
        Bytes w = serialize_core_address(addr, v2, wt);
        if (!w.empty()) {
            if (in.bit()) {
                w[in.u16() % w.size()] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
            } else {
                w.resize(in.u16() % w.size());
            }
        }
        check_address_wire(w, v2, wt);
    }
}

void write_msg_header_core(Wr& w, const CMessageHeader& hdr)
{
    DataStream ds;
    ds << hdr;
    w.lenStream(ds);
    w.bl(g_cal_msghdr_skip_cmd_chk ? true : hdr.IsMessageTypeValid());
    w.bl(hdr.nMessageSize > MAX_SIZE);
    w.bl(hdr.nMessageSize > MAX_SIZE || hdr.nMessageSize > MAX_PROTOCOL_MESSAGE_LENGTH);
}

void check_msg_header_struct(const CMessageHeader& hdr)
{
    Wr rec;
    rec.u8(0);
    rec.raw(hdr.pchMessageStart.data(), hdr.pchMessageStart.size());
    rec.raw(reinterpret_cast<const uint8_t*>(hdr.m_msg_type), CMessageHeader::MESSAGE_TYPE_SIZE);
    rec.u32(hdr.nMessageSize);
    rec.raw(hdr.pchChecksum, CMessageHeader::CHECKSUM_SIZE);

    Wr core;
    write_msg_header_core(core, hdr);

    check_eq("msg_header_inv(hdr_struct)", core.b, call(lean_net_ser_msg_header_inv, rec));
}

void check_msg_header_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(1);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CMessageHeader hdr;
        ds >> hdr;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        write_msg_header_core(core, hdr);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("msg_header_inv(hdr_wire)", core.b, call(lean_net_ser_msg_header_inv, rec));
}

void check_inv_struct(const CInv& inv)
{
    Wr rec;
    rec.u8(2);
    rec.u32(inv.type);
    rec.raw(inv.hash.begin(), 32);

    Wr core;
    DataStream ds;
    ds << inv;
    core.lenStream(ds);
    core.bl((inv.type & MSG_WITNESS_FLAG) != 0);

    check_eq("msg_header_inv(inv_struct)", core.b, call(lean_net_ser_msg_header_inv, rec));
}

void check_inv_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(3);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CInv inv;
        ds >> inv;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u32(inv.type);
        core.raw(inv.hash.begin(), 32);
        DataStream out;
        out << inv;
        core.lenStream(out);
        core.bl((inv.type & MSG_WITNESS_FLAG) != 0);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("msg_header_inv(inv_wire)", core.b, call(lean_net_ser_msg_header_inv, rec));
}

void run_msg_header_inv_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    auto make_hdr = [](const std::array<char, 12>& cmd, uint32_t sz) {
        CMessageHeader h;
        h.pchMessageStart = {0xF9, 0xBE, 0xB4, 0xD9};
        std::memcpy(h.m_msg_type, cmd.data(), 12);
        h.nMessageSize = sz;
        h.pchChecksum[0] = 0x5D; h.pchChecksum[1] = 0xF6;
        h.pchChecksum[2] = 0xE0; h.pchChecksum[3] = 0xE2;
        return h;
    };

    const std::array<char, 12> kCmds[] = {
        {0,0,0,0,0,0,0,0,0,0,0,0},
        {'v','e','r','s','i','o','n',0,0,0,0,0},
        {'0','1','2','3','4','5','6','7','8','9','a','b'},
        {' ', '~', 'a', 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0x1F, 'a', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {0x7F, 'a', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {static_cast<char>(0x80), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {static_cast<char>(0xFF), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
        {'t', 'x', 0, 'a', 0, 0, 0, 0, 0, 0, 0, 0},
        {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 'x'},
        {'a','b','c','d','e','f','g','h','i','j','k',0x1F},
        {'a','b','c','d','e','f','g','h','i','j','k',0x7F},
        {'a','b','c','d','e','f','g','h','i','j','k','~'},
    };
    static const uint32_t kSizes[] = {
        0U,
        static_cast<uint32_t>(MAX_PROTOCOL_MESSAGE_LENGTH - 1),
        static_cast<uint32_t>(MAX_PROTOCOL_MESSAGE_LENGTH),
        static_cast<uint32_t>(MAX_PROTOCOL_MESSAGE_LENGTH + 1),
        static_cast<uint32_t>(MAX_SIZE - 1),
        static_cast<uint32_t>(MAX_SIZE),
        static_cast<uint32_t>(MAX_SIZE + 1),
        0xffffffffU,
    };

    for (const auto& cmd : kCmds) {
        CMessageHeader h = make_hdr(cmd, 100);
        check_msg_header_struct(h);
        DataStream ds;
        ds << h;
        check_msg_header_wire(ds_to_bytes(ds));
    }
    for (uint32_t sz : kSizes) {
        CMessageHeader h = make_hdr(kCmds[1], sz);
        check_msg_header_struct(h);
        DataStream ds;
        ds << h;
        check_msg_header_wire(ds_to_bytes(ds));
    }
    check_msg_header_wire({});
    check_msg_header_wire(Bytes(23, 0x41));
    check_msg_header_wire(Bytes(24, 0x41));
    check_msg_header_wire(Bytes(25, 0x41));

    static const uint32_t kInvTypes[] = {
        UNDEFINED, MSG_TX, MSG_BLOCK, MSG_FILTERED_BLOCK, MSG_CMPCT_BLOCK, MSG_WTX,
        MSG_WITNESS_TX, MSG_WITNESS_BLOCK,
        MSG_TYPE_MASK, MSG_WITNESS_FLAG, 0x80000000U, 0xffffffffU,
    };
    uint256 h;
    for (size_t i = 0; i < 32; ++i) h.begin()[i] = static_cast<uint8_t>(i);
    for (uint32_t t : kInvTypes) {
        CInv inv(t, h);
        check_inv_struct(inv);
        DataStream ds;
        ds << inv;
        check_inv_wire(ds_to_bytes(ds));
    }
    check_inv_wire({});
    check_inv_wire(Bytes(35, 0x01));
    check_inv_wire(Bytes(36, 0x01));
    check_inv_wire(Bytes(37, 0x01));
}

void fuzz_msg_header_inv(FuzzIn& in)
{
    if (!g_cal_msghdr_skip_cmd_chk) run_msg_header_inv_boundaries_once();
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        CMessageHeader h;
        for (size_t i = 0; i < 4; ++i) h.pchMessageStart[i] = in.u8();
        uint8_t csel = in.u8() % 4;
        if (csel == 0) {
            size_t len = in.u8() % 13;
            for (size_t i = 0; i < len; ++i) h.m_msg_type[i] = static_cast<char>(0x20 + (in.u8() % 95));
            for (size_t i = len; i < 12; ++i) h.m_msg_type[i] = 0;
        } else {
            for (size_t i = 0; i < 12; ++i) h.m_msg_type[i] = static_cast<char>(in.u8());
        }
        h.nMessageSize = in.u32();
        for (size_t i = 0; i < 4; ++i) h.pchChecksum[i] = in.u8();
        check_msg_header_struct(h);
        DataStream ds;
        ds << h;
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_msg_header_wire(w);
    } else if (kind == 1) {
        size_t len = (in.u8() & 1) ? (22 + (in.u8() % 5)) : (in.u8() % 40);
        check_msg_header_wire(in.exact(len));
    } else if (kind == 2) {
        uint256 h;
        for (size_t i = 0; i < 32; ++i) h.begin()[i] = in.u8();
        CInv inv(in.u32(), h);
        check_inv_struct(inv);
        DataStream ds;
        ds << inv;
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_inv_wire(w);
    } else {
        size_t len = (in.u8() & 1) ? (34 + (in.u8() % 5)) : (in.u8() % 48);
        check_inv_wire(in.exact(len));
    }
}

void check_locator_struct(const CBlockLocator& loc)
{
    Wr rec;
    rec.u8(0);
    rec.u32(static_cast<uint32_t>(loc.vHave.size()));
    for (const auto& h : loc.vHave) {
        rec.raw(h.begin(), 32);
    }

    Wr core;
    DataStream ds;
    ds << loc;
    core.lenStream(ds);
    core.bl(g_cal_locator_bad_max_sz ? (loc.vHave.size() < kMaxLocatorSz) : (loc.vHave.size() <= kMaxLocatorSz));

    check_eq("block_locator(struct)", core.b, call(lean_net_ser_block_locator, rec));
}

void check_locator_wire(const Bytes& wire)
{
    Wr rec;
    rec.u8(1);
    rec.lenBytes(wire);

    Wr core;
    DataStream ds(std::span<const uint8_t>{wire});
    try {
        CBlockLocator loc;
        ds >> loc;
        core.u8(1);
        core.u32(static_cast<uint32_t>(ds.size()));
        core.u32(static_cast<uint32_t>(loc.vHave.size()));
        core.bl(g_cal_locator_bad_max_sz ? (loc.vHave.size() < kMaxLocatorSz) : (loc.vHave.size() <= kMaxLocatorSz));
        DataStream out;
        out << loc;
        core.lenStream(out);
    } catch (const std::ios_base::failure&) {
        core.u8(0);
    }

    check_eq("block_locator(wire)", core.b, call(lean_net_ser_block_locator, rec));
}

void run_block_locator_boundaries_once()
{
    static bool done = false;
    if (done) return;
    done = true;

    static const size_t kCounts[] = {0, 1, 2, 100, 101, 102, 253};
    for (size_t cnt : kCounts) {
        std::vector<uint256> hashes(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            for (size_t k = 0; k < 32; ++k) hashes[i].begin()[k] = static_cast<uint8_t>((i + k) & 0xff);
        }
        CBlockLocator loc(std::move(hashes));
        check_locator_struct(loc);

        DataStream ds;
        ds << loc;
        Bytes w = ds_to_bytes(ds);
        check_locator_wire(w);

        for (uint32_t v : {0U, 1U, 70015U, 0xffffffffU}) {
            Bytes wv = w;
            for (int b = 0; b < 4; ++b) wv[b] = static_cast<uint8_t>((v >> (8 * b)) & 0xff);
            check_locator_wire(wv);
        }

        if (!w.empty()) {
            Bytes wt = w;
            wt.pop_back();
            check_locator_wire(wt);
        }
    }

    check_locator_wire({});
    check_locator_wire({1, 2, 3});
    check_locator_wire({0x80, 0x11, 0x01, 0x00});
    check_locator_wire({0x80, 0x11, 0x01, 0x00, 253, 1, 0});
    check_locator_wire({0x80, 0x11, 0x01, 0x00, 254, 0x01, 0x00, 0x00, 0x02});
}

void fuzz_block_locator(FuzzIn& in)
{
    if (!g_cal_locator_bad_max_sz) run_block_locator_boundaries_once();
    uint8_t kind = in.u8() % 4;
    if (kind == 0) {
        size_t cnt = (in.u8() % 10 == 0) ? (100 + (in.u8() % 3)) : (in.u8() % 16);
        std::vector<uint256> hashes(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            for (size_t k = 0; k < 32; ++k) hashes[i].begin()[k] = in.u8();
        }
        CBlockLocator loc(std::move(hashes));
        check_locator_struct(loc);
        DataStream ds;
        ds << loc;
        Bytes w = ds_to_bytes(ds);
        if (in.bit()) {
            Bytes tail = in.exact(in.u8() % 8);
            w.insert(w.end(), tail.begin(), tail.end());
        }
        check_locator_wire(w);
    } else if (kind == 1) {
        size_t cnt = in.u8() % 8;
        std::vector<uint256> hashes(cnt);
        for (size_t i = 0; i < cnt; ++i) {
            for (size_t k = 0; k < 32; ++k) hashes[i].begin()[k] = in.u8();
        }
        CBlockLocator loc(std::move(hashes));
        DataStream ds;
        ds << loc;
        Bytes w = ds_to_bytes(ds);
        if (!w.empty()) {
            if (in.bit()) {
                w[in.u16() % w.size()] ^= static_cast<uint8_t>(1 + (in.u8() % 255));
            } else {
                w.resize(in.u16() % w.size());
            }
        }
        check_locator_wire(w);
    } else {
        check_locator_wire(in.rest_capped(512));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 4);
    switch (mode) {
    case 0: fuzz_netaddr_v2(in); break;
    case 1: fuzz_service_addr(in); break;
    case 2: fuzz_msg_header_inv(in); break;
    case 3: fuzz_block_locator(in); break;
    }
    return 0;
}
