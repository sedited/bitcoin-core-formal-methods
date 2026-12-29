#ifndef FM_LEAN_FUZZ_COMMON_H
#define FM_LEAN_FUZZ_COMMON_H

#include <lean/lean.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

extern "C" {
void lean_initialize_runtime_module();
void lean_io_mark_end_initialization();
}

namespace lean_fuzz {

using Bytes = std::vector<uint8_t>;

inline void init(lean_object* (*init_ffi)(uint8_t))
{
    static bool done = false;
    if (done) return;
    lean_initialize_runtime_module();
    lean_object* res = init_ffi(1);
    if (!lean_io_result_is_ok(res)) {
        lean_io_result_show_error(res);
        std::abort();
    }
    lean_dec_ref(res);
    lean_io_mark_end_initialization();
    done = true;
}

template <typename Fn>
inline void ensure_init(lean_object* (*init_ffi)(uint8_t), Fn&& setup)
{
    static bool done = false;
    if (done) return;
    init(init_ffi);
    setup();
    done = true;
}

inline int forced_mode(std::initializer_list<const char*> names)
{
    const char* env = std::getenv("FUZZ_MODE");
    if (!env) return -1;
    int i = 0;
    for (const char* name : names) {
        if (std::strcmp(env, name) == 0 || std::strcmp(env, std::to_string(i).c_str()) == 0) return i;
        ++i;
    }
    return -1;
}

inline bool cal_eq(const char* name)
{
    if (const char* env = std::getenv("CAL_MUTANT")) {
        if (std::strcmp(env, name) == 0) return true;
    }
    if (const char* env = std::getenv("FUZZ_CAL")) {
        if (std::strcmp(env, name) == 0) return true;
    }
    return false;
}

inline int cal_index(std::initializer_list<const char*> names)
{
    int i = 1;
    for (const char* name : names) {
        if (cal_eq(name)) return i;
        ++i;
    }
    return 0;
}

inline lean_object* to_lean_bytes(const std::vector<uint8_t>& v)
{
    lean_object* arr = lean_alloc_sarray(1, v.size(), v.size());
    if (!v.empty()) std::memcpy(lean_sarray_cptr(arr), v.data(), v.size());
    return arr;
}

inline std::vector<uint8_t> from_lean_bytes(lean_object* out)
{
    size_t n = lean_sarray_size(out);
    std::vector<uint8_t> res(n);
    if (n > 0) std::memcpy(res.data(), lean_sarray_cptr(out), n);
    lean_dec(out);
    return res;
}

inline void check_eq(const char* name, const Bytes& core, const Bytes& lean)
{
    if (core == lean) return;
    std::fprintf(stderr, "MISMATCH in %s: core_len=%zu lean_len=%zu\n", name, core.size(), lean.size());
    size_t lim = std::min(core.size(), lean.size());
    size_t diff = lim;
    for (size_t i = 0; i < lim; ++i) {
        if (core[i] != lean[i]) {
            diff = i;
            break;
        }
    }
    if (diff < lim) {
        std::fprintf(stderr, "  first diff at byte %zu: core=0x%02x lean=0x%02x\n", diff, core[diff], lean[diff]);
    }
    size_t start = diff > 8 ? diff - 8 : 0;
    size_t end_c = std::min(core.size(), start + 32);
    size_t end_l = std::min(lean.size(), start + 32);
    std::fprintf(stderr, "  core[%zu..%zu):", start, end_c);
    for (size_t i = start; i < end_c; ++i) std::fprintf(stderr, " %02x", core[i]);
    std::fprintf(stderr, "\n  lean[%zu..%zu):", start, end_l);
    for (size_t i = start; i < end_l; ++i) std::fprintf(stderr, " %02x", lean[i]);
    std::fprintf(stderr, "\n");
    std::abort();
}

struct FuzzIn {
    const uint8_t* p;
    size_t n;
    size_t o;

    FuzzIn(const uint8_t* data, size_t size, size_t off = 0) : p{data}, n{size}, o{off} {}

    size_t rem() const { return o < n ? n - o : 0; }
    bool eof() const { return o >= n; }

    uint8_t u8() { return o < n ? p[o++] : 0; }
    bool bit() { return (u8() & 1) != 0; }
    bool bl() { return bit(); }
    uint16_t u16()
    {
        uint16_t lo = u8();
        uint16_t hi = u8();
        return static_cast<uint16_t>(lo | (hi << 8));
    }
    uint32_t u32()
    {
        uint32_t x = 0;
        for (int i = 0; i < 4; ++i) x |= static_cast<uint32_t>(u8()) << (8 * i);
        return x;
    }
    uint64_t u64()
    {
        uint64_t x = 0;
        for (int i = 0; i < 8; ++i) x |= static_cast<uint64_t>(u8()) << (8 * i);
        return x;
    }
    int32_t i32() { return static_cast<int32_t>(u32()); }
    int64_t i64() { return static_cast<int64_t>(u64()); }
    size_t pick(size_t m) { return m == 0 ? 0 : static_cast<size_t>(u8()) % m; }
    Bytes exact(size_t k)
    {
        Bytes out(k, 0);
        for (size_t i = 0; i < k; ++i) out[i] = u8();
        return out;
    }
    Bytes take(size_t len)
    {
        size_t m = std::min(len, rem());
        Bytes out(p + o, p + o + m);
        o += m;
        return out;
    }
    Bytes rest()
    {
        Bytes out(p + o, p + n);
        o = n;
        return out;
    }
    Bytes rest_capped(size_t cap) { return take(cap); }
    Bytes take_upto(size_t max_len)
    {
        size_t len = max_len == 0 ? 0 : static_cast<size_t>(u8()) % (max_len + 1);
        return take(len);
    }
    Bytes exact_upto(size_t max_len)
    {
        size_t len = max_len == 0 ? 0 : static_cast<size_t>(u8()) % (max_len + 1);
        return exact(len);
    }
    std::string rest_str(size_t max_len)
    {
        size_t m = std::min(rem(), max_len);
        std::string s(reinterpret_cast<const char*>(p + o), m);
        o += m;
        return s;
    }
};

struct Wr {
    Bytes b;

    void u8(uint8_t x) { b.push_back(x); }
    void bl(bool x) { u8(x ? 1 : 0); }
    void u16(uint16_t x)
    {
        b.push_back(static_cast<uint8_t>(x & 0xff));
        b.push_back(static_cast<uint8_t>((x >> 8) & 0xff));
    }
    void u32(uint32_t x)
    {
        for (int i = 0; i < 4; ++i) b.push_back(static_cast<uint8_t>((x >> (8 * i)) & 0xff));
    }
    void i32(int32_t x) { u32(static_cast<uint32_t>(x)); }
    void u64(uint64_t x)
    {
        for (int i = 0; i < 8; ++i) b.push_back(static_cast<uint8_t>((x >> (8 * i)) & 0xff));
    }
    void i64(int64_t x) { u64(static_cast<uint64_t>(x)); }
    void raw(const uint8_t* ptr, size_t len)
    {
        if (len > 0) b.insert(b.end(), ptr, ptr + len);
    }
    void raw(const Bytes& vec) { b.insert(b.end(), vec.begin(), vec.end()); }
    void raw(std::span<const std::byte> s) { raw(reinterpret_cast<const uint8_t*>(s.data()), s.size()); }
    void bytes(const uint8_t* ptr, size_t len)
    {
        u32(static_cast<uint32_t>(len));
        raw(ptr, len);
    }
    void bytes(const Bytes& vec) { bytes(vec.data(), vec.size()); }
    void bytes(std::string_view s) { bytes(reinterpret_cast<const uint8_t*>(s.data()), s.size()); }
    void bytes(std::span<const std::byte> s) { bytes(reinterpret_cast<const uint8_t*>(s.data()), s.size()); }
    void lenBytes(const uint8_t* ptr, size_t len) { bytes(ptr, len); }
    void lenBytes(const Bytes& vec) { bytes(vec); }
    void str(std::string_view s) { bytes(s); }
    void bytes64(const uint8_t* ptr, size_t len)
    {
        u64(static_cast<uint64_t>(len));
        raw(ptr, len);
    }
    void bytes64(const Bytes& vec) { bytes64(vec.data(), vec.size()); }
    void bytes64(std::string_view s) { bytes64(reinterpret_cast<const uint8_t*>(s.data()), s.size()); }
    void opt_u32(std::optional<uint32_t> x)
    {
        if (!x) u8(0);
        else { u8(1); u32(*x); }
    }
    void opt_u64(std::optional<uint64_t> x)
    {
        if (!x) u8(0);
        else { u8(1); u64(*x); }
    }
    void opt_i64(std::optional<int64_t> x)
    {
        if (!x) u8(0);
        else { u8(1); i64(*x); }
    }
    const Bytes& v() const { return b; }
    Bytes& v() { return b; }
};

struct Rd {
    const uint8_t* p;
    size_t n;
    size_t o;

    explicit Rd(const Bytes& b, size_t off = 0) : p{b.data()}, n{b.size()}, o{off} {}
    Rd(const uint8_t* data, size_t size, size_t off = 0) : p{data}, n{size}, o{off} {}

    size_t rem() const { return o < n ? n - o : 0; }
    bool eof() const { return o >= n; }

    void need(size_t k) const
    {
        if (k > rem()) {
            std::fprintf(stderr, "lean_fuzz::Rd short read at %zu: need %zu, have %zu\n", o, k, rem());
            std::abort();
        }
    }

    uint8_t u8()
    {
        need(1);
        return p[o++];
    }
    bool bl() { return u8() != 0; }
    uint16_t u16()
    {
        need(2);
        uint16_t x = static_cast<uint16_t>(p[o]) | (static_cast<uint16_t>(p[o + 1]) << 8);
        o += 2;
        return x;
    }
    uint32_t u32()
    {
        need(4);
        uint32_t x = 0;
        for (int i = 0; i < 4; ++i) x |= static_cast<uint32_t>(p[o + i]) << (8 * i);
        o += 4;
        return x;
    }
    int32_t i32() { return static_cast<int32_t>(u32()); }
    uint64_t u64()
    {
        need(8);
        uint64_t x = 0;
        for (int i = 0; i < 8; ++i) x |= static_cast<uint64_t>(p[o + i]) << (8 * i);
        o += 8;
        return x;
    }
    int64_t i64() { return static_cast<int64_t>(u64()); }
    Bytes raw(size_t k)
    {
        need(k);
        Bytes out(p + o, p + o + k);
        o += k;
        return out;
    }
    Bytes bytes() { return raw(u32()); }
    Bytes bytes64() { return raw(static_cast<size_t>(u64())); }
};

inline Bytes call(lean_object* (*fn)(lean_object*), const Bytes& req)
{
    return from_lean_bytes(fn(to_lean_bytes(req)));
}

inline Bytes call(lean_object* (*fn)(lean_object*), const Wr& req)
{
    return call(fn, req.b);
}

}

#endif
