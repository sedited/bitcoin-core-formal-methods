#include <lean/lean.h>
#include <lean_fuzz_common.h>

#include "fuzz/secp_fuzz.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <utility>
#include <vector>

extern "C" {
lean_object* initialize_secp256k1_Ffi(uint8_t builtin);
#define SECP_AREA(row, id) \
    lean_object* lean_secp_area_##id(lean_object* rec); \
    SECP_AREA_API(plain, id) \
    SECP_AREA_API(verify, id)
#include "fuzz/areas.def"
#undef SECP_AREA
}

extern "C" void secp_real_abort(void)
{
    std::abort();
}

namespace {

using Bytes = std::vector<unsigned char>;

struct Group {
    void (*init)(void);
    int (*nsubs)(void);
    const secp_sub* (*subs)(void);
    int (*gen)(int, secp_fin*, unsigned char*);
    int (*run)(int, const unsigned char*, unsigned char*);
};

struct Area {
    const char* row;
    lean_object* (*lean)(lean_object*);
    Group g[2];
};

#define SECP_GROUP_FNS(grp, id) \
    {secp_##grp##_##id##_init, secp_##grp##_##id##_nsubs, secp_##grp##_##id##_subs, secp_##grp##_##id##_gen, \
     secp_##grp##_##id##_run}
#define SECP_AREA(row, id) {#row, lean_secp_area_##id, {SECP_GROUP_FNS(plain, id), SECP_GROUP_FNS(verify, id)}},
Area g_areas[] = {
#include "fuzz/areas.def"
};
#undef SECP_AREA

constexpr int N_AREAS = sizeof(g_areas) / sizeof(g_areas[0]);

struct Stat {
    uint64_t runs = 0;
    uint64_t aborts[2] = {0, 0};
};

std::vector<int> g_avail;
int g_forced = -1;
bool g_stats = false;
bool g_cal_ignore_verify_mode = false;
std::map<std::pair<int, int>, Stat> g_stat;

bool available(const Area& a)
{
    for (const Group& g : a.g) {
        if (!g.init || !g.nsubs || !g.subs || !g.gen || !g.run) return false;
    }
    return true;
}

void print_stats()
{
    for (const auto& [k, s] : g_stat) {
        const Area& a = g_areas[k.first];
        std::fprintf(stderr, "secp-stats %s %s runs=%llu plain_aborts=%llu verify_aborts=%llu\n", a.row,
                     a.g[0].subs()[k.second].name, (unsigned long long)s.runs, (unsigned long long)s.aborts[0],
                     (unsigned long long)s.aborts[1]);
    }
}

void check_area(const Area& a)
{
    int n = a.g[0].nsubs();
    if (n <= 0 || n != a.g[1].nsubs()) {
        std::fprintf(stderr, "secp area %s: bad sub-mode count\n", a.row);
        std::abort();
    }
    for (int i = 0; i < n; ++i) {
        const secp_sub& p = a.g[0].subs()[i];
        const secp_sub& v = a.g[1].subs()[i];
        if (std::strcmp(p.name, v.name) != 0 || p.in != v.in || p.out != v.out || p.in + 2 > SECP_REC_MAX ||
            p.out > SECP_REC_MAX) {
            std::fprintf(stderr, "secp area %s: inconsistent sub-mode %d\n", a.row, i);
            std::abort();
        }
    }
}

void ensure_init()
{
    lean_fuzz::ensure_init(initialize_secp256k1_Ffi, [] {
        const char* env = std::getenv("FUZZ_MODE");
        for (int i = 0; i < N_AREAS; ++i) {
            bool av = available(g_areas[i]);
            if (env && std::strcmp(env, g_areas[i].row) == 0) {
                if (!av) {
                    std::fprintf(stderr, "secp area %s is not implemented in this build\n", env);
                    std::abort();
                }
                g_forced = i;
            }
            if (!av) continue;
            g_areas[i].g[0].init();
            g_areas[i].g[1].init();
            check_area(g_areas[i]);
            g_avail.push_back(i);
        }
        if (env && g_forced < 0) {
            std::fprintf(stderr, "unknown FUZZ_MODE %s\n", env);
            std::abort();
        }
        g_stats = std::getenv("SECP_FUZZ_STATS") != nullptr;
        g_cal_ignore_verify_mode = lean_fuzz::cal_eq("ignore_verify_mode");
        if (g_stats) std::atexit(print_stats);
    });
}

void dump_hex(const char* tag, const unsigned char* p, size_t n)
{
    std::fprintf(stderr, "  %s (%zu):", tag, n);
    for (size_t i = 0; i < n; ++i) std::fprintf(stderr, "%s%02x", i % 32 == 0 ? "\n    " : "", p[i]);
    std::fprintf(stderr, "\n");
}

void run_area(int ai, secp_fin& f)
{
    const Area& a = g_areas[ai];
    int sub = fin_u8(&f) % a.g[0].nsubs();
    const secp_sub& s = a.g[0].subs()[sub];
    static unsigned char rec[SECP_REC_MAX];
    static unsigned char out[SECP_REC_MAX];
    int gr = a.g[0].gen(sub, &f, rec);
    if (gr < 0) {
        std::fprintf(stderr, "SECP256K1 GEN ABORT area=%s sub=%s\n", a.row, s.name);
        std::abort();
    }
    if (gr == 0) return;
    Stat* st = g_stats ? &g_stat[{ai, sub}] : nullptr;
    if (st) st->runs++;
    for (int chk = 0; chk < 2; ++chk) {
        int aborted = a.g[chk].run(sub, rec, out);
        if (st && aborted) st->aborts[chk]++;
        Bytes req(s.in + 2);
        req[0] = static_cast<unsigned char>(sub);
        req[1] = static_cast<unsigned char>(g_cal_ignore_verify_mode ? 0 : chk);
        std::memcpy(req.data() + 2, rec, s.in);
        Bytes lean = lean_fuzz::call(a.lean, req);
        bool ok;
        if (aborted) {
            ok = lean.size() == 1 && lean[0] == 0;
        } else {
            ok = lean.size() == s.out + 1 && lean[0] == 1 && std::memcmp(lean.data() + 1, out, s.out) == 0;
        }
        if (!ok) {
            std::fprintf(stderr, "SECP256K1 DIFF MISMATCH area=%s sub=%s build=%s c_aborted=%d lean_tag=%d\n", a.row,
                         s.name, chk ? "verify" : "plain", aborted, lean.empty() ? -1 : lean[0]);
            dump_hex("record", rec, s.in);
            if (!aborted) dump_hex("c", out, s.out);
            if (lean.size() > 1) dump_hex("lean", lean.data() + 1, lean.size() - 1);
            std::abort();
        }
    }
}

}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size)
{
    ensure_init();
    if (size < 2) return 0;
    secp_fin f{data, size, 0};
    int mode = g_forced;
    if (mode < 0) mode = g_avail[fin_u8(&f) % g_avail.size()];
    run_area(mode, f);
    return 0;
}
