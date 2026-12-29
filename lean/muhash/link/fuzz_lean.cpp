#define MUHASH_CORE_NS c64
#include <muhash_core.h>

#include <crypto/common.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

extern "C" {
lean_object* initialize_muhash_Ffi(uint8_t builtin);
lean_object* lean_muhash_num_mul(lean_object* rec);
lean_object* lean_muhash_num_div(lean_object* rec);
lean_object* lean_muhash_num_bytes(lean_object* rec);
lean_object* lean_muhash_to_num3072(lean_object* rec);
lean_object* lean_muhash_ops(lean_object* rec);
lean_object* lean_muhash_ser(lean_object* rec);
}

namespace {

using lean_fuzz::call;
using lean_fuzz::check_eq;

using muhash_link::Bytes;
using muhash_link::Bytes384;
using muhash_link::NUM_BYTES;
using muhash_link::Op;
using muhash_link::Wr;

int g_forced_mode = -1;
bool g_cal_num_mul_swap_sq = false;
bool g_cal_num_div_swap_args = false;
bool g_cal_num_bytes_no_overflow = false;
bool g_cal_to_num3072_drop_byte = false;
bool g_cal_remove_as_insert = false;
bool g_cal_ser_swap_num_den = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_muhash_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"num_mul", "num_div", "num_bytes", "to_num3072", "muhash_ops", "muhash_ser"});
        g_cal_num_mul_swap_sq = lean_fuzz::cal_eq("num_mul_swap_sq");
        g_cal_num_div_swap_args = lean_fuzz::cal_eq("num_div_swap_args");
        g_cal_num_bytes_no_overflow = lean_fuzz::cal_eq("num_bytes_no_overflow");
        g_cal_to_num3072_drop_byte = lean_fuzz::cal_eq("to_num3072_drop_byte");
        g_cal_remove_as_insert = lean_fuzz::cal_eq("remove_as_insert");
        g_cal_ser_swap_num_den = lean_fuzz::cal_eq("ser_swap_num_den");
    });
}

Bytes384 make_top_minus(uint32_t sub)
{
    Bytes384 b{};
    b.fill(0xff);
    uint32_t low = static_cast<uint32_t>(0) - sub;
    WriteLE32(b.data(), low);
    return b;
}

struct FuzzIn : lean_fuzz::FuzzIn {
    using lean_fuzz::FuzzIn::FuzzIn;
    Bytes bytes(size_t maxLen) { return exact_upto(maxLen); }
    Bytes384 num3072_bytes()
    {
        Bytes384 b{};
        uint8_t kind = u8() % 8;
        if (kind == 0) {
            b.fill(0);
        } else if (kind == 1) {
            b.fill(0);
            b[0] = 1;
        } else if (kind == 2) {
            b = make_top_minus(1103717);
        } else if (kind == 3) {
            b = make_top_minus(1103718);
        } else if (kind == 4) {
            b.fill(0xff);
            uint32_t sub = u32() % 2000000;
            WriteLE32(b.data(), static_cast<uint32_t>(0) - sub);
            uint8_t pert = u8();
            if (pert & 1) b[4 + (u16() % (NUM_BYTES - 4))] = u8();
        } else if (kind == 5) {
            b.fill(0);
            for (size_t i = 0; i < 16; ++i) b[i] = u8();
        } else {
            for (size_t i = 0; i < NUM_BYTES; ++i) b[i] = u8();
        }
        return b;
    }
};

void check_both(const char* name, const Bytes& lean, const Bytes& c64, const Bytes& c32)
{
    check_eq(name, c64, lean);
    check_eq(name, c32, lean);
}

void fuzz_num_mul(FuzzIn& in)
{
    Bytes384 ab = in.num3072_bytes();
    Bytes384 bb = in.num3072_bytes();
    Wr rec;
    rec.raw(ab.data(), ab.size());
    rec.raw(bb.data(), bb.size());
    Bytes lean = call(lean_muhash_num_mul, rec.b);
    const Bytes384& ca = g_cal_num_mul_swap_sq ? bb : ab;
    const Bytes384& cb = g_cal_num_mul_swap_sq ? ab : bb;
    check_both("num_mul", lean, muhash_link::c64::num_mul(ca, cb), muhash_link::c32::num_mul(ca, cb));
}

void fuzz_num_div(FuzzIn& in)
{
    Bytes384 ab = in.num3072_bytes();
    Bytes384 bb = in.num3072_bytes();
    Wr rec;
    rec.raw(ab.data(), ab.size());
    rec.raw(bb.data(), bb.size());
    Bytes lean = call(lean_muhash_num_div, rec.b);
    const Bytes384& ca = g_cal_num_div_swap_args ? bb : ab;
    const Bytes384& cb = g_cal_num_div_swap_args ? ab : bb;
    check_both("num_div", lean, muhash_link::c64::num_div(ca, cb), muhash_link::c32::num_div(ca, cb));
}

void fuzz_num_bytes(FuzzIn& in)
{
    Bytes384 ab = in.num3072_bytes();
    Wr rec;
    rec.raw(ab.data(), ab.size());
    Bytes lean = call(lean_muhash_num_bytes, rec.b);
    Bytes c64 = muhash_link::c64::num_bytes(ab);
    Bytes c32 = muhash_link::c32::num_bytes(ab);
    if (g_cal_num_bytes_no_overflow && c64.size() > NUM_BYTES + 1 && c32.size() > NUM_BYTES + 1 && c64[NUM_BYTES + 1] != 0) {
        c64[NUM_BYTES] = 0;
        c32[NUM_BYTES] = 0;
    }
    check_both("num_bytes", lean, c64, c32);
}

void fuzz_to_num3072(FuzzIn& in)
{
    Bytes data = in.bytes(200);
    Wr rec;
    rec.bytes(data);
    Bytes lean = call(lean_muhash_to_num3072, rec.b);
    Bytes core_data = (g_cal_to_num3072_drop_byte && !data.empty() && data.back() != 0) ? Bytes(data.begin(), data.end() - 1) : data;
    check_both("to_num3072", lean, muhash_link::c64::to_num3072(core_data), muhash_link::c32::to_num3072(core_data));
}

void fuzz_muhash_ops(FuzzIn& in)
{
    uint32_t nOps = 1 + (in.u8() % 8);
    Wr rec;
    rec.u32(nOps);
    std::vector<Op> ops;
    for (uint32_t i = 0; i < nOps; ++i) {
        Op o{};
        o.op = in.u8() % 7;
        o.dst = in.u8() % 4;
        o.src = in.u8() % 4;
        rec.u8(o.op);
        rec.u8(o.dst);
        rec.u8(o.src);
        if (o.op == 0 || o.op == 1 || o.op == 4) {
            o.data = in.bytes(64);
            rec.bytes(o.data);
        }
        ops.push_back(std::move(o));
    }
    Bytes lean = call(lean_muhash_ops, rec.b);
    if (g_cal_remove_as_insert) {
        for (auto& o : ops) {
            if (o.op == 1) o.op = 0;
        }
    }
    check_both("muhash_ops", lean, muhash_link::c64::ops(ops), muhash_link::c32::ops(ops));
}

void fuzz_muhash_ser(FuzzIn& in)
{
    uint8_t kind = in.u8() & 1;
    Wr rec;
    rec.u8(kind);
    if (kind == 0) {
        Bytes384 nb = in.num3072_bytes();
        Bytes384 db = in.num3072_bytes();
        rec.raw(nb.data(), nb.size());
        rec.raw(db.data(), db.size());
        Bytes lean = call(lean_muhash_ser, rec.b);
        const Bytes384& cn = g_cal_ser_swap_num_den ? db : nb;
        const Bytes384& cd = g_cal_ser_swap_num_den ? nb : db;
        check_both("muhash_ser", lean, muhash_link::c64::ser_load(cn, cd), muhash_link::c32::ser_load(cn, cd));
    } else {
        Bytes e1 = in.bytes(64);
        Bytes e2 = in.bytes(64);
        rec.bytes(e1);
        rec.bytes(e2);
        Bytes lean = call(lean_muhash_ser, rec.b);
        const Bytes& ce1 = g_cal_ser_swap_num_den ? e2 : e1;
        const Bytes& ce2 = g_cal_ser_swap_num_den ? e1 : e2;
        check_both("muhash_ser", lean, muhash_link::c64::ser_roundtrip(ce1, ce2), muhash_link::c32::ser_roundtrip(ce1, ce2));
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 1) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 6);
    switch (mode) {
    case 0: fuzz_num_mul(in); break;
    case 1: fuzz_num_div(in); break;
    case 2: fuzz_num_bytes(in); break;
    case 3: fuzz_to_num3072(in); break;
    case 4: fuzz_muhash_ops(in); break;
    case 5: fuzz_muhash_ser(in); break;
    }
    return 0;
}
