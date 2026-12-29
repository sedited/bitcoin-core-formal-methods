#include <bech32.h>
#include <lean/lean.h>
#include <lean_fuzz_common.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

extern "C" {
lean_object* initialize_bech32_Ffi(uint8_t builtin);
lean_object* lean_bech32_encode(lean_object* rec);
lean_object* lean_bech32_decode(lean_object* rec);
lean_object* lean_bech32_locate_errors(lean_object* rec);
}

namespace {

using lean_fuzz::Bytes;
using lean_fuzz::FuzzIn;
using lean_fuzz::call;
using lean_fuzz::check_eq;

int g_forced_mode = -1;
bool g_cal_swap_const = false;
bool g_cal_ignore_case = false;
bool g_cal_wrong_limit = false;

void ensure_lean_init()
{
    lean_fuzz::ensure_init(initialize_bech32_Ffi, [] {
        g_forced_mode = lean_fuzz::forced_mode({"encode", "decode", "locate_errors"});
        g_cal_swap_const = lean_fuzz::cal_eq("swap_const");
        g_cal_ignore_case = lean_fuzz::cal_eq("ignore_case");
        g_cal_wrong_limit = lean_fuzz::cal_eq("wrong_limit");
    });
}

struct Wr : lean_fuzz::Wr {
    void ints(const std::vector<int>& v)
    {
        u32(static_cast<uint32_t>(v.size()));
        for (int x : v) u32(static_cast<uint32_t>(x));
    }
};

uint8_t encode_encoding(bech32::Encoding enc)
{
    switch (enc) {
    case bech32::Encoding::BECH32: return 1;
    case bech32::Encoding::BECH32M: return 2;
    case bech32::Encoding::INVALID: return 0;
    }
    return 0;
}

std::string make_valid_hrp(FuzzIn& in, size_t max_len)
{
    size_t len = 1 + (in.u8() % max_len);
    std::string hrp;
    hrp.reserve(len);
    for (size_t i = 0; i < len; ++i) {
        uint8_t c = static_cast<uint8_t>(33 + (in.u8() % 94));
        if (c >= 'A' && c <= 'Z') c = static_cast<uint8_t>(c - 'A' + 'a');
        hrp.push_back(static_cast<char>(c));
    }
    return hrp;
}

std::string make_structured_input(FuzzIn& in, bech32::CharLimit limit)
{
    uint8_t kind = in.u8() % 6;
    if (kind == 0) {
        Bytes raw = in.rest();
        if (raw.size() > 1100) raw.resize(1100);
        return std::string(reinterpret_cast<const char*>(raw.data()), raw.size());
    }
    bech32::Encoding enc = in.bit() ? bech32::Encoding::BECH32M : bech32::Encoding::BECH32;
    size_t max_hrp = (limit == bech32::CharLimit::SILENT_PAYMENTS) ? 20 : 12;
    std::string hrp = make_valid_hrp(in, max_hrp);
    size_t dlen = 0;
    if (limit == bech32::CharLimit::SILENT_PAYMENTS) {
        size_t max_dlen = (hrp.size() + 7 < 1030) ? (1030 - hrp.size() - 7) : 0;
        uint8_t lmode = in.u8() % 4;
        if (lmode == 0) {
            size_t target = 1018 + (in.u8() % 13);
            dlen = (target > hrp.size() + 7) ? (target - hrp.size() - 7) : 0;
        } else if (lmode == 1) {
            dlen = static_cast<size_t>(in.u16()) % (max_dlen + 1);
        } else {
            dlen = in.u8() % 160;
        }
        if (dlen > max_dlen) dlen = max_dlen;
    } else {
        dlen = in.u8() % 95;
    }
    Bytes vals(dlen);
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ static_cast<uint64_t>(dlen);
    for (size_t i = 0; i < dlen; ++i) {
        uint8_t v = !in.eof() ? in.u8() : static_cast<uint8_t>((rng ^= rng << 13, rng ^= rng >> 7, rng ^= rng << 17));
        vals[i] = static_cast<uint8_t>(v & 31);
    }
    std::string s = bech32::Encode(enc, hrp, vals);

    if (kind == 2) {
        for (char& c : s) {
            if (c >= 'a' && c <= 'z') c = static_cast<char>(c - 'a' + 'A');
        }
    } else if (kind == 3 && !s.empty()) {
        size_t pos = in.u16() % s.size();
        if (s[pos] >= 'a' && s[pos] <= 'z') s[pos] = static_cast<char>(s[pos] - 'a' + 'A');
    } else if (kind == 4 && !s.empty()) {
        static constexpr char CS[] = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";
        size_t nerr = 1 + (in.u8() % 3);
        for (size_t k = 0; k < nerr; ++k) {
            size_t pos = in.u16() % s.size();
            s[pos] = CS[in.u8() & 31];
        }
    } else if (kind == 5 && !s.empty()) {
        size_t pos = in.u16() % s.size();
        s[pos] = static_cast<char>(in.u8());
    }
    return s;
}

void fuzz_encode(FuzzIn& in)
{
    bool is_m = in.bit();
    bech32::Encoding enc = is_m ? bech32::Encoding::BECH32M : bech32::Encoding::BECH32;
    std::string hrp = make_valid_hrp(in, 32);
    size_t dlen = in.u8() % 128;
    Bytes vals(dlen);
    for (size_t i = 0; i < dlen; ++i) vals[i] = static_cast<uint8_t>(in.u8() & 31);

    Wr rec;
    rec.u8(encode_encoding(enc));
    rec.str(hrp);
    rec.bytes(vals);

    bech32::Encoding core_enc = enc;
    if (g_cal_swap_const) {
        core_enc = (enc == bech32::Encoding::BECH32) ? bech32::Encoding::BECH32M : bech32::Encoding::BECH32;
    }
    std::string out = bech32::Encode(core_enc, hrp, vals);

    Wr core;
    core.str(out);

    check_eq("encode", core.b, call(lean_bech32_encode, rec));
}

void fuzz_decode(FuzzIn& in)
{
    bool sp = in.bit();
    bech32::CharLimit limit = sp ? bech32::CharLimit::SILENT_PAYMENTS : bech32::CharLimit::BECH32;
    std::string s = make_structured_input(in, limit);

    Wr rec;
    rec.u8(sp ? 1 : 0);
    rec.str(s);

    std::string core_s = s;
    if (g_cal_ignore_case) {
        for (char& c : core_s) {
            if (c >= 'A' && c <= 'Z') c = static_cast<char>(c - 'A' + 'a');
        }
    }
    bech32::DecodeResult res = bech32::Decode(core_s, limit);

    Wr core;
    core.u8(encode_encoding(res.encoding));
    core.str(res.hrp);
    core.bytes(res.data);

    check_eq("decode", core.b, call(lean_bech32_decode, rec));
}

void fuzz_locate_errors(FuzzIn& in)
{
    bool sp = in.bit();
    bech32::CharLimit limit = sp ? bech32::CharLimit::SILENT_PAYMENTS : bech32::CharLimit::BECH32;
    std::string s = make_structured_input(in, limit);

    Wr rec;
    rec.u8(sp ? 1 : 0);
    rec.str(s);

    bech32::CharLimit core_limit = g_cal_wrong_limit ? bech32::CharLimit::SILENT_PAYMENTS : limit;
    auto [msg, locs] = bech32::LocateErrors(s, core_limit);

    Wr core;
    core.str(msg);
    core.ints(locs);

    check_eq("locate_errors", core.b, call(lean_bech32_locate_errors, rec));
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_lean_init();
    if (size < 2) return 0;
    FuzzIn in{data, size, 0};
    int mode = (g_forced_mode >= 0) ? g_forced_mode : static_cast<int>(in.u8() % 3);
    switch (mode) {
    case 0: fuzz_encode(in); break;
    case 1: fuzz_decode(in); break;
    case 2: fuzz_locate_errors(in); break;
    }
    return 0;
}
