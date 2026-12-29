#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <netaddress.h>
#include <netgroup.h>
#include <serialize.h>
#include <streams.h>
#include <util/asmap.h>

#include <arpa/inet.h>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <span>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_asmap_Ffi(uint8_t builtin);
lean_object* lean_asmap_sanity(lean_object* rec);
lean_object* lean_asmap_interpret(lean_object* rec);
lean_object* lean_asmap_netgroup(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::Wr;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_lsb_bits = false;
bool g_cal_sanity_bits_off = false;
bool g_cal_netgroup_no_asmap = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_asmap_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"sanity", "interpret", "netgroup"});
        g_cal_lsb_bits = lean_fuzz::cal_eq("lsb_bits");
        g_cal_sanity_bits_off = lean_fuzz::cal_eq("sanity_bits_off");
        g_cal_netgroup_no_asmap = lean_fuzz::cal_eq("netgroup_no_asmap");
    });
}

struct BitVec {
    std::vector<bool> bits;
    void push(bool b) { bits.push_back(b); }
    void append(const BitVec& o) { bits.insert(bits.end(), o.bits.begin(), o.bits.end()); }
    void write_bits(uint32_t val, uint32_t minval, std::span<const uint8_t> sizes)
    {
        val -= minval;
        for (size_t i = 0; i < sizes.size(); ++i) {
            uint8_t s = sizes[i];
            uint32_t span = (s < 31) ? (1U << s) : 0x80000000U;
            if (i + 1 == sizes.size() || val < span) {
                if (i + 1 < sizes.size()) push(false);
                for (int b = s - 1; b >= 0; --b) {
                    push(((val >> b) & 1U) != 0);
                }
                return;
            }
            push(true);
            val -= span;
        }
    }
    void write_type(uint32_t op)
    {
        static constexpr uint8_t S[]{0, 0, 1};
        write_bits(op, 0, S);
    }
    void write_asn(uint32_t asn)
    {
        static constexpr uint8_t S[]{15, 16, 17, 18, 19, 20, 21, 22, 23, 24};
        if (asn == 0) asn = 1;
        if (asn > 33521664U) asn = 33521664U;
        write_bits(asn, 1, S);
    }
    void write_match(uint32_t mval)
    {
        static constexpr uint8_t S[]{1, 2, 3, 4, 5, 6, 7, 8};
        write_bits(mval, 2, S);
    }
    void write_jump(uint32_t jump)
    {
        static constexpr uint8_t S[]{5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30};
        write_bits(jump, 17, S);
    }
    Bytes to_bytes() const
    {
        Bytes out((bits.size() + 7) / 8, 0);
        for (size_t i = 0; i < bits.size(); ++i) {
            if (bits[i]) out[i / 8] |= static_cast<uint8_t>(1U << (i % 8));
        }
        return out;
    }
};

BitVec build_tree(FuzzIn& in, int bits_left, int prev_op, bool had_incomp, int depth)
{
    BitVec bv;
    if (bits_left == 0 || depth <= 0) {
        if (prev_op == 3 && bits_left > 0) {
            int max_len = std::min(8, bits_left);
            int len = 1 + static_cast<int>(in.u8() % max_len);
            uint32_t pat = in.u8() & ((1U << len) - 1);
            bv.write_type(2);
            bv.write_match((1U << len) | pat);
            bv.write_type(0);
            bv.write_asn(1 + (in.u32() % 33521664U));
            return bv;
        }
        bv.write_type(0);
        bv.write_asn(1 + (in.u32() % 33521664U));
        return bv;
    }
    uint8_t sel = in.u8() % 8;
    if (sel == 0 && prev_op != 3) {
        bv.write_type(0);
        bv.write_asn(1 + (in.u32() % 33521664U));
        return bv;
    }
    if (sel == 1 && prev_op != 3 && bits_left > 0) {
        bv.write_type(3);
        bv.write_asn(1 + (in.u32() % 33521664U));
        bv.append(build_tree(in, bits_left, 3, false, depth - 1));
        return bv;
    }
    if (sel < 5) {
        int max_len = std::min(8, bits_left);
        int len = (prev_op == 2 && had_incomp) ? 8 : (1 + static_cast<int>(in.u8() % max_len));
        if (len <= bits_left) {
            uint32_t pat = in.u8() & ((1U << len) - 1);
            bv.write_type(2);
            bv.write_match((1U << len) | pat);
            bv.append(build_tree(in, bits_left - len, 2, len < 8, depth - 1));
            return bv;
        }
    }
    BitVec left = build_tree(in, bits_left - 1, 1, false, depth - 1);
    BitVec right = build_tree(in, bits_left - 1, 1, false, depth - 1);
    bv.write_type(1);
    bv.write_jump(static_cast<uint32_t>(left.bits.size()));
    bv.append(left);
    bv.append(right);
    return bv;
}

std::span<const std::byte> as_span(const Bytes& v)
{
    return std::span<const std::byte>(reinterpret_cast<const std::byte*>(v.data()), v.size());
}

CNetAddr make_cnetaddr(uint8_t net, Bytes& raw)
{
    CNetAddr addr;
    if (net == 0) {
        raw.clear();
        return addr;
    }
    if (net == 1) {
        raw.resize(ADDR_IPV4_SIZE, 0);
        struct in_addr in4 {};
        std::memcpy(&in4, raw.data(), ADDR_IPV4_SIZE);
        addr = CNetAddr{in4};
    } else if (net == 2) {
        raw.resize(ADDR_IPV6_SIZE, 0);
        addr.SetLegacyIPv6(raw);
        if (!addr.IsIPv6()) {
            raw[0] = 0x26;
            addr.SetLegacyIPv6(raw);
        }
    } else if (net == 6) {
        raw.resize(ADDR_INTERNAL_SIZE, 0);
        Bytes v6(ADDR_IPV6_SIZE, 0);
        std::memcpy(v6.data(), INTERNAL_IN_IPV6_PREFIX.data(), INTERNAL_IN_IPV6_PREFIX.size());
        std::memcpy(v6.data() + INTERNAL_IN_IPV6_PREFIX.size(), raw.data(), ADDR_INTERNAL_SIZE);
        addr.SetLegacyIPv6(v6);
    } else {
        uint8_t bip155 = 0;
        size_t full_sz = 0;
        if (net == 3) {
            bip155 = CNetAddr::BIP155Network::TORV3;
            full_sz = ADDR_TORV3_SIZE;
        } else if (net == 4) {
            bip155 = CNetAddr::BIP155Network::I2P;
            full_sz = ADDR_I2P_SIZE;
        } else {
            bip155 = CNetAddr::BIP155Network::CJDNS;
            full_sz = ADDR_CJDNS_SIZE;
        }
        raw.resize(full_sz, 0);
        DataStream ds{};
        ds << bip155;
        WriteCompactSize(ds, raw.size());
        ds.write(std::as_bytes(std::span{raw}));
        ds >> CNetAddr::V2(addr);
    }
    return addr;
}

void fuzz_sanity(FuzzIn& in)
{
    uint8_t flags = in.u8();
    uint32_t bits = (flags & 1) ? 128U : static_cast<uint32_t>(in.u8() % 129);
    Bytes asmap;
    if ((flags & 2) != 0) {
        asmap = build_tree(in, static_cast<int>(bits), 1, false, 4).to_bytes();
        if ((flags & 4) != 0 && !asmap.empty()) {
            size_t idx = in.u8() % asmap.size();
            asmap[idx] ^= in.u8();
        }
    } else {
        asmap = in.rest();
        if (asmap.size() > 256) asmap.resize(256);
    }

    Wr rec;
    rec.u32(bits);
    rec.bytes(asmap);

    int core_bits = g_cal_sanity_bits_off ? ((bits > 0) ? static_cast<int>(bits - 1) : 1) : static_cast<int>(bits);
    bool ok = SanityCheckAsmap(as_span(asmap), core_bits);
    bool std_ok = CheckStandardAsmap(as_span(asmap));

    Wr core;
    core.bl(ok);
    core.bl(std_ok);

    check_eq("sanity", core.b, call(lean_asmap_sanity, rec));
}

void fuzz_interpret(FuzzIn& in)
{
    uint8_t flags = in.u8();
    size_t ip_len = (flags & 1) ? 16 : (1 + (in.u8() % 16));
    Bytes ip = in.take(ip_len);
    ip.resize(ip_len, 0);
    Bytes asmap;
    uint8_t am_mode = (flags >> 1) & 3;
    if (am_mode == 1) {
        asmap = in.rest();
        if (asmap.size() > 256) asmap.resize(256);
    } else if (am_mode == 2) {
        asmap = build_tree(in, static_cast<int>(ip_len * 8), 1, false, 5).to_bytes();
        if (!asmap.empty()) {
            uint8_t mut = in.u8() % 3;
            if (mut == 0) {
                asmap[in.u8() % asmap.size()] ^= static_cast<uint8_t>(1U | in.u8());
            } else if (mut == 1) {
                asmap.resize(in.u8() % asmap.size());
            } else {
                asmap.push_back(in.u8());
            }
        }
    } else {
        asmap = build_tree(in, static_cast<int>(ip_len * 8), 1, false, 5).to_bytes();
    }

    Wr rec;
    rec.bytes(asmap);
    rec.bytes(ip);

    bool ok = SanityCheckAsmap(as_span(asmap), static_cast<int>(ip.size() * 8));
    Wr core;
    core.bl(ok);
    if (ok) {
        Bytes core_ip = ip;
        if (g_cal_lsb_bits) {
            for (uint8_t& byte : core_ip) {
                uint8_t rev = 0;
                for (int b = 0; b < 8; ++b) {
                    if ((byte >> b) & 1U) rev |= static_cast<uint8_t>(1U << (7 - b));
                }
                byte = rev;
            }
        }
        uint32_t asn = Interpret(as_span(asmap), as_span(core_ip));
        core.bl(true);
        core.u32(asn);
    } else {
        core.bl(false);
        core.u32(0);
    }

    check_eq("interpret", core.b, call(lean_asmap_interpret, rec));
}

void fuzz_netgroup(FuzzIn& in)
{
    uint8_t flags = in.u8();
    uint8_t net = static_cast<uint8_t>(flags % 7);
    size_t raw_len = (net == 0) ? 0 : (net == 1) ? 4 : (net == 2) ? 16 : (net == 3) ? ADDR_TORV3_SIZE : (net == 4) ? ADDR_I2P_SIZE : (net == 5) ? ADDR_CJDNS_SIZE : ADDR_INTERNAL_SIZE;
    Bytes raw = in.take(raw_len);
    raw.resize(raw_len, 0);
    if (net == 2) {
        uint8_t pfx = (flags >> 3) & 7;
        if (pfx == 1) {
            static constexpr uint8_t p[12]{0, 0x64, 0xff, 0x9b, 0, 0, 0, 0, 0, 0, 0, 0};
            std::memcpy(raw.data(), p, 12);
        } else if (pfx == 2) {
            static constexpr uint8_t p[12]{0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0, 0};
            std::memcpy(raw.data(), p, 12);
        } else if (pfx == 3) {
            raw[0] = 0x20;
            raw[1] = 0x02;
        } else if (pfx == 4) {
            raw[0] = 0x20;
            raw[1] = 0x01;
            raw[2] = 0x00;
            raw[3] = 0x00;
        } else if (pfx == 5) {
            raw[0] = 0x20;
            raw[1] = 0x01;
            raw[2] = 0x04;
            raw[3] = 0x70;
        }
    } else if (net == 5 && ((flags >> 3) & 1) == 0) {
        raw[0] = 0xfc;
    }

    CNetAddr addr = make_cnetaddr(net, raw);
    uint32_t nc = addr.GetNetClass();
    uint8_t am_sel = (flags >> 6) & 3;
    Bytes asmap;
    if (am_sel == 1) {
        asmap = build_tree(in, 128, 1, false, 4).to_bytes();
    } else if (am_sel == 2) {
        Bytes cand = in.rest();
        if (cand.size() > 128) cand.resize(128);
        if ((nc != NET_IPV4 && nc != NET_IPV6) || SanityCheckAsmap(as_span(cand), 128)) {
            asmap = std::move(cand);
        } else {
            asmap = build_tree(in, 128, 1, false, 4).to_bytes();
        }
    } else if (am_sel == 3) {
        Bytes cand = build_tree(in, 128, 1, false, 4).to_bytes();
        if (!cand.empty()) cand[in.u8() % cand.size()] ^= static_cast<uint8_t>(1U | in.u8());
        if ((nc != NET_IPV4 && nc != NET_IPV6) || SanityCheckAsmap(as_span(cand), 128)) {
            asmap = std::move(cand);
        }
    }

    std::vector<std::byte> am_bytes(asmap.size());
    if (!asmap.empty()) std::memcpy(am_bytes.data(), asmap.data(), asmap.size());

    std::unique_ptr<NetGroupManager> ngm;
    if (am_bytes.empty() || g_cal_netgroup_no_asmap) {
        ngm = std::make_unique<NetGroupManager>(NetGroupManager::NoAsmap());
    } else if ((in.u8() & 1) == 0) {
        ngm = std::make_unique<NetGroupManager>(NetGroupManager::WithEmbeddedAsmap(am_bytes));
    } else {
        std::vector<std::byte> copy = am_bytes;
        ngm = std::make_unique<NetGroupManager>(NetGroupManager::WithLoadedAsmap(std::move(copy)));
    }
    if (!g_cal_netgroup_no_asmap && ngm->GetAsmapVersion() != AsmapVersion(am_bytes)) std::abort();

    Wr rec;
    rec.bytes(asmap);
    rec.u8(net);
    rec.bytes(raw);

    auto grp = ngm->GetGroup(addr);
    Bytes gbytes(grp.begin(), grp.end());
    Wr core;
    core.bl(ngm->UsingASMap());
    core.u32(ngm->GetMappedAS(addr));
    core.bytes(gbytes);

    check_eq("netgroup", core.b, call(lean_asmap_netgroup, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 3);
    switch (mode) {
    case 0: fuzz_sanity(in); break;
    case 1: fuzz_interpret(in); break;
    case 2: fuzz_netgroup(in); break;
    }
    return 0;
}
