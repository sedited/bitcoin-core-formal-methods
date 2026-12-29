#ifndef SECP_CPP_AREA_H
#define SECP_CPP_AREA_H

#ifndef SECP_GRP
#error "SECP_GRP must be plain or verify"
#endif

#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>

#include "secp_fuzz.h"

extern "C" volatile int secp_lib_armed;

namespace {
struct secp_lib_unwind {};
secp_fin* secp_f = nullptr;
[[maybe_unused]] uint64_t rnd() { return fin_u64(secp_f); }
}

extern "C" [[noreturn]] void secp_lib_throw(void) { throw secp_lib_unwind{}; }

extern "C" [[noreturn]] void secp_cpp_assert_fail(const char* expr, const char* file, unsigned int line, const char* fn)
{
#ifdef SECP_CPP_ASSERT_UNWINDS
    if (secp_lib_armed) {
        secp_lib_armed = 0;
        throw secp_lib_unwind{};
    }
    std::fprintf(stderr, "%s:%u: %s: Assertion `%s' failed.\n", file, line, fn, expr);
    secp_real_abort();
#else
    __assert_fail(expr, file, line, fn);
#endif
}

#define SECP_CPP_AREA_DEFINE(id, subs, init_fn, gen_fn, run_fn) \
    extern "C" void SECP_CAT(secp_, SECP_GRP, _##id, _init)(void) { init_fn(); } \
    extern "C" int SECP_CAT(secp_, SECP_GRP, _##id, _nsubs)(void) { return (int)(sizeof(subs) / sizeof(subs[0])); } \
    extern "C" const secp_sub* SECP_CAT(secp_, SECP_GRP, _##id, _subs)(void) { return subs; } \
    extern "C" int SECP_CAT(secp_, SECP_GRP, _##id, _gen)(int sub, secp_fin* f, unsigned char* rec) { \
        secp_f = f; \
        std::memset(rec, 0, subs[sub].in); \
        secp_lib_armed = 1; \
        try { \
            int r = gen_fn(sub, rec); \
            secp_lib_armed = 0; \
            return r; \
        } catch (const secp_lib_unwind&) { \
            secp_lib_armed = 0; \
            return -1; \
        } \
    } \
    extern "C" int SECP_CAT(secp_, SECP_GRP, _##id, _run)(int sub, const unsigned char* rec, unsigned char* out) { \
        std::memset(out, 0, subs[sub].out); \
        secp_lib_armed = 1; \
        try { \
            run_fn(sub, rec, out); \
            secp_lib_armed = 0; \
            return 0; \
        } catch (const secp_lib_unwind&) { \
            secp_lib_armed = 0; \
            std::memset(out, 0, subs[sub].out); \
            return 1; \
        } \
    }

#endif
