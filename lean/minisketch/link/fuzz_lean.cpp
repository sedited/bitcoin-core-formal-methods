#include <lean/lean.h>
#include <lean_fuzz_common.h>
#include <minisketch.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

extern "C" {
lean_object* initialize_minisketch_Ffi(uint8_t builtin);
lean_object* lean_minisketch_add_merge_ser(lean_object* rec);
lean_object* lean_minisketch_decode(lean_object* rec);
lean_object* lean_minisketch_capacity(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
int g_forced_impl = -1;
bool g_cal_skip_add = false;
bool g_cal_short_cap = false;
bool g_cal_fpbits_off = false;
std::vector<uint32_t> g_supported_bits;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_minisketch_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"add_merge_ser", "decode", "capacity"});
        if (const char* impl = std::getenv("FUZZ_IMPL")) {
            g_forced_impl = std::atoi(impl);
        }
        g_cal_skip_add = lean_fuzz::cal_eq("drop_add");
        g_cal_short_cap = lean_fuzz::cal_eq("short_cap");
        g_cal_fpbits_off = lean_fuzz::cal_eq("fpbits_off");
        uint32_t max_impl = minisketch_implementation_max();
        for (uint32_t b = 2; b <= 64; ++b) {
            if (!minisketch_bits_supported(b)) continue;
            if (g_forced_impl >= 0) {
                uint32_t ui = static_cast<uint32_t>(g_forced_impl);
                if (ui <= max_impl && minisketch_implementation_supported(b, ui)) {
                    g_supported_bits.push_back(b);
                }
            } else {
                g_supported_bits.push_back(b);
            }
        }
    });
}

uint32_t pick_bits(lean_fuzz::FuzzIn& in)
{
    if (g_supported_bits.empty()) return 32;
    return g_supported_bits[in.pick(g_supported_bits.size())];
}

uint64_t field_mask(uint32_t bits)
{
    return bits >= 64 ? ~0ULL : ((1ULL << bits) - 1ULL);
}

struct Wr : lean_fuzz::Wr {
    void u64s(const std::vector<uint64_t>& v)
    {
        u32(static_cast<uint32_t>(v.size()));
        for (uint64_t x : v) u64(x);
    }
};

uint32_t pick_impl(uint32_t bits, lean_fuzz::FuzzIn& in)
{
    uint32_t max_impl = minisketch_implementation_max();
    if (g_forced_impl >= 0 && static_cast<uint32_t>(g_forced_impl) <= max_impl &&
        minisketch_implementation_supported(bits, static_cast<uint32_t>(g_forced_impl))) {
        return static_cast<uint32_t>(g_forced_impl);
    }
    std::vector<uint32_t> avail;
    for (uint32_t i = 0; i <= max_impl; ++i) {
        if (minisketch_implementation_supported(bits, i)) avail.push_back(i);
    }
    if (avail.empty()) return 0;
    return avail[in.pick(avail.size())];
}

void fuzz_add_merge_ser(lean_fuzz::FuzzIn& in)
{
    const uint32_t bits = pick_bits(in);
    if (!minisketch_bits_supported(bits)) return;
    uint32_t impl = pick_impl(bits, in);
    uint32_t cap1 = static_cast<uint32_t>(in.u8() % 25);
    uint32_t cap2 = static_cast<uint32_t>(in.u8() % 25);
    size_t n1 = in.u8() % 20;
    size_t n2 = in.u8() % 20;
    std::vector<uint64_t> elems1(n1), elems2(n2);
    for (size_t i = 0; i < n1; ++i) elems1[i] = in.u64();
    for (size_t i = 0; i < n2; ++i) elems2[i] = in.u64();
    size_t ser1_sz = (static_cast<size_t>(bits) * cap1 + 7) / 8;
    Bytes raw = in.exact(ser1_sz);
    uint64_t extra = in.u64();

    Wr rec;
    rec.u32(bits);
    rec.u32(cap1);
    rec.u32(cap2);
    rec.u64s(elems1);
    rec.u64s(elems2);
    rec.bytes(raw);
    rec.u64(extra);

    minisketch* s1 = minisketch_create(bits, impl, cap1);
    minisketch* s2 = minisketch_create(bits, impl, cap2);
    if (!s1 || !s2) {
        minisketch_destroy(s1);
        minisketch_destroy(s2);
        return;
    }
    if (minisketch_bits(s1) != bits || minisketch_capacity(s1) != cap1 || minisketch_implementation(s1) != impl) {
        std::abort();
    }
    uint64_t mask = field_mask(bits);
    bool skipped_one = false;
    for (uint64_t e : elems1) {
        if (g_cal_skip_add && !skipped_one && (e & mask) != 0) {
            skipped_one = true;
            continue;
        }
        minisketch_add_uint64(s1, e);
    }
    for (uint64_t e : elems2) minisketch_add_uint64(s2, e);

    unsigned char dummy = 0;
    size_t sz1 = minisketch_serialized_size(s1);
    Bytes ser1(sz1);
    minisketch_serialize(s1, ser1.empty() ? &dummy : ser1.data());

    size_t sz2 = minisketch_serialized_size(s2);
    Bytes ser2(sz2);
    minisketch_serialize(s2, ser2.empty() ? &dummy : ser2.data());

    minisketch* sm = minisketch_clone(s1);
    size_t mcap = minisketch_merge(sm, s2);
    Bytes ser_m(minisketch_serialized_size(sm));
    minisketch_serialize(sm, ser_m.empty() ? &dummy : ser_m.data());

    minisketch* sd = minisketch_create(bits, impl, cap1);
    minisketch_deserialize(sd, raw.empty() ? &dummy : raw.data());
    minisketch_add_uint64(sd, extra);
    Bytes ser_d(minisketch_serialized_size(sd));
    minisketch_serialize(sd, ser_d.empty() ? &dummy : ser_d.data());

    minisketch_destroy(s1);
    minisketch_destroy(s2);
    minisketch_destroy(sm);
    minisketch_destroy(sd);

    Wr core;
    core.bl(true);
    core.u32(static_cast<uint32_t>(sz1));
    core.bytes(ser1);
    core.bytes(ser2);
    core.u32(static_cast<uint32_t>(mcap));
    core.bytes(ser_m);
    core.bytes(ser_d);

    check_eq("add_merge_ser", core.b, call(lean_minisketch_add_merge_ser, rec));
}

void fuzz_decode(lean_fuzz::FuzzIn& in)
{
    const uint32_t bits = pick_bits(in);
    if (!minisketch_bits_supported(bits)) return;
    uint32_t impl = pick_impl(bits, in);
    uint32_t cap = static_cast<uint32_t>(in.u8() % 17);
    uint32_t max_count = static_cast<uint32_t>(in.u8() % (cap + 4));
    uint8_t submode = static_cast<uint8_t>(in.u8() % 3);
    uint64_t seed = in.u64();

    Wr rec;
    rec.u32(bits);
    rec.u32(cap);
    rec.u32(max_count);
    rec.u8(submode);

    minisketch* sk = minisketch_create(bits, impl, cap);
    if (!sk) return;
    minisketch_set_seed(sk, seed);

    if (submode == 0) {
        size_t n = in.u8() % (cap + 4);
        std::vector<uint64_t> elems(n);
        for (size_t i = 0; i < n; ++i) {
            elems[i] = in.u64();
            minisketch_add_uint64(sk, elems[i]);
        }
        rec.u64s(elems);
    } else if (submode == 1) {
        size_t n1 = in.u8() % (cap + 3);
        size_t n2 = in.u8() % (cap + 3);
        std::vector<uint64_t> elems1(n1), elems2(n2);
        minisketch* sk2 = minisketch_create(bits, impl, cap);
        for (size_t i = 0; i < n1; ++i) {
            elems1[i] = in.u64();
            minisketch_add_uint64(sk, elems1[i]);
        }
        for (size_t i = 0; i < n2; ++i) {
            elems2[i] = in.u64();
            minisketch_add_uint64(sk2, elems2[i]);
        }
        minisketch_merge(sk, sk2);
        minisketch_destroy(sk2);
        rec.u64s(elems1);
        rec.u64s(elems2);
    } else {
        unsigned char dummy = 0;
        size_t sz = minisketch_serialized_size(sk);
        Bytes raw = in.exact(sz);
        minisketch_deserialize(sk, raw.empty() ? &dummy : raw.data());
        rec.bytes(raw);
    }

    size_t core_max = max_count;
    if (g_cal_short_cap && core_max > 0) core_max -= 1;
    std::vector<uint64_t> out(core_max);
    ssize_t ret = minisketch_decode(sk, core_max, out.empty() ? nullptr : out.data());
    minisketch_destroy(sk);

    Wr core;
    if (ret < 0) {
        core.bl(false);
        core.u32(0);
    } else {
        out.resize(static_cast<size_t>(ret));
        std::sort(out.begin(), out.end());
        core.bl(true);
        core.u32(static_cast<uint32_t>(out.size()));
        for (uint64_t x : out) core.u64(x);
    }

    check_eq("decode", core.b, call(lean_minisketch_decode, rec));
}

void fuzz_capacity(lean_fuzz::FuzzIn& in)
{
    uint8_t sel = in.u8();
    uint32_t bits;
    if ((sel & 3) == 0) {
        bits = in.u8() % 18;
    } else if ((sel & 3) == 1) {
        bits = 32;
    } else if ((sel & 3) == 2) {
        bits = in.u8() % 68;
    } else {
        bits = in.u32() % 512;
    }
    uint64_t max_elems = ((sel >> 2) & 1) ? static_cast<uint64_t>(in.u16()) : static_cast<uint64_t>(in.u32());
    uint64_t cap = ((sel >> 3) & 1) ? static_cast<uint64_t>(in.u16()) : static_cast<uint64_t>(in.u32());
    if ((sel >> 4) == 0) {
        max_elems = in.u64();
        cap = in.u64();
    }
    uint32_t fpbits = ((sel >> 5) & 1) ? static_cast<uint32_t>(in.u8()) : (in.u32() % 1024);

    Wr rec;
    rec.u32(bits);
    rec.u64(max_elems);
    rec.u64(cap);
    rec.u32(fpbits);

    uint32_t core_fp = fpbits;
    if (g_cal_fpbits_off) core_fp = (core_fp > 0) ? (core_fp - 1) : (core_fp + 1);

    size_t c = minisketch_compute_capacity(bits, static_cast<size_t>(max_elems), core_fp);
    size_t m = minisketch_compute_max_elements(bits, static_cast<size_t>(cap), fpbits);

    Wr core;
    core.u64(static_cast<uint64_t>(c));
    core.u64(static_cast<uint64_t>(m));

    check_eq("capacity", core.b, call(lean_minisketch_capacity, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    lean_fuzz::FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 3);
    switch (mode) {
    case 0: fuzz_add_merge_ser(in); break;
    case 1: fuzz_decode(in); break;
    case 2: fuzz_capacity(in); break;
    }
    return 0;
}
