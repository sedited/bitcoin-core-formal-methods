#include "cpp_area.h"

#if defined(__x86_64__) || defined(__i386__)
#define ENABLE_SSE41 1
#define ENABLE_AVX2 1
#define ENABLE_X86_SHANI 1
#endif
#include <crypto/sha256.cpp>

#include <pubkey.h>
#include <uint256.h>

#include <cstdint>
#include <cstdio>
#include <cstring>
#include <span>
#include <string>

namespace {

constexpr size_t SHA_MAXLEN{5000};
constexpr size_t SHA_MAXCH{1500};
constexpr size_t SHA_REC{24 + 2 * SHA_MAXCH + SHA_MAXLEN};

const secp_sub sha256_core_subs[] = {
    {"write_generic", SHA_REC, 64}, {"write_sse4", SHA_REC, 64}, {"write_avx2", SHA_REC, 64}, {"write_shani", SHA_REC, 64},
    {"tweak_generic", 65, 64},      {"tweak_sse4", 65, 64},      {"tweak_avx2", 65, 64},      {"tweak_shani", 65, 64}};

const sha256_implementation::UseImplementation IMPLS[4] = {
    sha256_implementation::STANDARD, sha256_implementation::USE_SSE4, sha256_implementation::USE_SSE4_AND_AVX2,
    sha256_implementation::USE_SSE4_AND_SHANI};

const char* const IMPL_NAMES[4] = {"standard", "sse4(1way);sse41(4way)", "sse4(1way);sse41(4way);avx2(8way)",
                                   "x86_shani(1way;2way)"};

int g_impl = -1;
bool g_supported[4] = {true, false, false, false};

void select_impl(int i)
{
    if (g_impl == i) return;
    std::string got = SHA256AutoDetect(IMPLS[i]);
    if (got != IMPL_NAMES[i]) {
        std::fprintf(stderr, "sha256_core: wanted %s, got %s\n", IMPL_NAMES[i], got.c_str());
        secp_real_abort();
    }
    g_impl = i;
}

void put64(unsigned char* p, uint64_t x)
{
    for (int i = 0; i < 8; ++i) p[i] = static_cast<unsigned char>(x >> (8 * i));
}

uint64_t get64(const unsigned char* p)
{
    uint64_t x = 0;
    for (int i = 0; i < 8; ++i) x |= uint64_t{p[i]} << (8 * i);
    return x;
}

size_t pick(size_t m) { return fin_u8(secp_f) % m; }

size_t u16r()
{
    size_t lo = fin_u8(secp_f);
    return lo | (size_t{fin_u8(secp_f)} << 8);
}

void fill(unsigned char* msg, size_t n, int pat)
{
    for (size_t i = 0; i < n; ++i) {
        if (pat == 0) msg[i] = 0;
        else if (pat == 1) msg[i] = 0xff;
        else if (pat == 2) msg[i] = static_cast<unsigned char>(i);
        else msg[i] = fin_u8(secp_f);
    }
}

size_t split(size_t* ch, size_t rest, int how)
{
    size_t nch = 0;
    if (how == 0) {
        ch[nch++] = rest;
    } else if (how == 1) {
        while (rest) {
            ch[nch++] = 1;
            rest--;
        }
    } else if (how == 2) {
        while (rest) {
            size_t c = pick(70);
            if (c > rest) c = rest;
            ch[nch++] = c;
            rest -= c;
            if (nch + 2 >= SHA_MAXCH) {
                ch[nch++] = rest;
                rest = 0;
            }
        }
        ch[nch++] = 0;
    } else {
        while (rest) {
            size_t c = pick(200);
            if (pick(4) == 0) c = 64 - pick(3);
            if (c > rest) c = rest;
            ch[nch++] = c;
            rest -= c;
            if (pick(8) == 0 && nch + 2 < SHA_MAXCH) ch[nch++] = 0;
            if (nch + 2 >= SHA_MAXCH) {
                ch[nch++] = rest;
                rest = 0;
            }
        }
    }
    return nch;
}

int gen_write(unsigned char* r)
{
    static const size_t lens[] = {0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 1000};
    static size_t ch[SHA_MAXCH];
    size_t msglen, kb;
    int pat, how;
    if (fin_u8(secp_f) & 1) {
        msglen = lens[pick(11)];
        kb = pick(3);
        pat = static_cast<int>(pick(4));
        how = static_cast<int>(pick(4));
    } else {
        msglen = u16r() % 1100;
        if (pick(4) == 0) msglen = u16r() % 130;
        if (pick(64) == 0) msglen = u16r() % SHA_MAXLEN;
        kb = pick(3);
        pat = 3;
        how = 2 + static_cast<int>(pick(2));
    }
    if (64 * kb > msglen) kb = 0;
    fill(r + 24 + 2 * SHA_MAXCH, msglen, pat);
    size_t nch = split(ch, msglen - 64 * kb, how);
    put64(r, msglen);
    put64(r + 8, kb);
    put64(r + 16, nch);
    for (size_t i = 0; i < nch; ++i) {
        r[24 + 2 * i] = static_cast<unsigned char>(ch[i]);
        r[25 + 2 * i] = static_cast<unsigned char>(ch[i] >> 8);
    }
    return 1;
}

int gen_tweak(unsigned char* r)
{
    for (int i = 0; i < 65; ++i) r[i] = fin_u8(secp_f);
    unsigned char k = fin_u8(secp_f);
    if (k % 4 == 0) {
        std::memset(r, k & 4 ? 0xff : 0, 32);
        std::memset(r + 33, k & 8 ? 0xff : 0, 32);
    }
    r[32] = static_cast<unsigned char>(pick(3) == 0 ? 0 : 1);
    return 1;
}

bool g_cal_sha256_drop_tweak_root = false;

void sha256_core_init()
{
    g_cal_sha256_drop_tweak_root = secp_cal_eq("sha256_drop_tweak_root") != 0;
    for (int i = 0; i < 4; ++i) {
        g_supported[i] = (SHA256AutoDetect(IMPLS[i]) == IMPL_NAMES[i]);
    }
    g_impl = -1;
    select_impl(0);
}

int sha256_core_gen(int sub, unsigned char* r)
{
    if (!g_supported[sub % 4]) return 0;
    return sub < 4 ? gen_write(r) : gen_tweak(r);
}

void run_write(const unsigned char* r, unsigned char* o)
{
    const unsigned char* msg = r + 24 + 2 * SHA_MAXCH;
    size_t kblocks = get64(r + 8), nch = get64(r + 16), off = 64 * kblocks;
    CSHA256 h;
    if (kblocks) h.Write(msg, 64 * kblocks);
    for (size_t i = 0; i < nch; ++i) {
        size_t c = size_t{r[24 + 2 * i]} | (size_t{r[25 + 2 * i]} << 8);
        h.Write(msg + off, c);
        off += c;
    }
    h.Finalize(o);
}

void run_tweak(const unsigned char* r, unsigned char* o)
{
    XOnlyPubKey key{std::span<const unsigned char>{r, 32}};
    uint256 root{std::span<const unsigned char>{r + 33, 32}};
    uint256 t = key.ComputeTapTweakHash((r[32] && !g_cal_sha256_drop_tweak_root) ? &root : nullptr);
    std::memcpy(o, t.begin(), 32);
}

void sha256_core_run(int sub, const unsigned char* r, unsigned char* o)
{
    select_impl(sub % 4);
    if (sub < 4) run_write(r, o);
    else run_tweak(r, o);
    std::memcpy(o + 32, o, 32);
}

}

SECP_CPP_AREA_DEFINE(sha256_core, sha256_core_subs, sha256_core_init, sha256_core_gen, sha256_core_run)
