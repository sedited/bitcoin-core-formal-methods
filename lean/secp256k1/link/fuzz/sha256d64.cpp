#include "cpp_area.h"

#include <crypto/sha256.h>
#include <hash.h>
#include <uint256.h>

#include <cstdint>
#include <cstring>
#include <span>
#include <string>
#include <vector>

#define ENABLE_SSE41
#define ENABLE_AVX2
#define ENABLE_X86_SHANI
#define NDEBUG
#include <crypto/sha256.cpp>
#undef NDEBUG
#include <cassert>

namespace {

constexpr size_t MAXBLOCKS{126};
constexpr size_t MAXLEN{3000};
constexpr size_t MAXCH{64};
constexpr size_t D64_IN{10 + 64 * MAXBLOCKS};
constexpr size_t D64_OUT{64 * MAXBLOCKS};
constexpr size_t H_CH{16};
constexpr size_t H_ALIGN{H_CH + 8 * MAXCH};
constexpr size_t H_MSG{H_ALIGN + 1};
constexpr size_t H_IN{H_MSG + MAXLEN};
constexpr size_t H_OUT{192};

constexpr int NIMPL{4};

const secp_sub d64_subs[] = {
    {"d64_generic", D64_IN, D64_OUT},
    {"d64_sse4", D64_IN, D64_OUT},
    {"d64_avx2", D64_IN, D64_OUT},
    {"d64_shani", D64_IN, D64_OUT},
    {"hash_generic", H_IN, H_OUT},
    {"hash_sse4", H_IN, H_OUT},
    {"hash_shani", H_IN, H_OUT},
};

const sha256_implementation::UseImplementation impl_use[NIMPL] = {
    sha256_implementation::STANDARD,
    sha256_implementation::USE_SSE4,
    sha256_implementation::USE_SSE4_AND_AVX2,
    sha256_implementation::USE_SSE4_AND_SHANI,
};

const char* const impl_want[NIMPL] = {
    "standard",
    "sse4(1way);sse41(4way)",
    "sse4(1way);sse41(4way);avx2(8way)",
    "x86_shani(1way;2way)",
};

const int hash_impl[3] = {0, 1, 3};

bool avail[NIMPL];
int cur = -1;

int sub_impl(int sub) { return sub < NIMPL ? sub : hash_impl[sub - NIMPL]; }

void use(int impl)
{
    if (cur == impl) return;
    SHA256AutoDetect(impl_use[impl]);
    cur = impl;
}

void put64(unsigned char* p, uint64_t x)
{
    for (int i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

uint64_t get64(const unsigned char* p)
{
    uint64_t x = 0;
    for (int i = 0; i < 8; ++i) x |= uint64_t{p[i]} << (8 * i);
    return x;
}

void fill(unsigned char* p, size_t n, int kind)
{
    for (size_t i = 0; i < n; ++i) {
        unsigned char r = fin_u8(secp_f);
        p[i] = kind == 0 ? 0 : kind == 1 ? 0xff : r;
    }
}

void d64_init()
{
    for (int i = 0; i < NIMPL; ++i) avail[i] = SHA256AutoDetect(impl_use[i]) == impl_want[i];
    cur = -1;
}

int gen_d64(unsigned char* r)
{
    uint64_t blocks = fin_u8(secp_f) % 2 ? fin_u8(secp_f) % 41 : rnd() % (MAXBLOCKS + 1);
    int kind = fin_u8(secp_f) % 7;
    put64(r, blocks);
    r[8] = fin_u8(secp_f) % 8;
    r[9] = fin_u8(secp_f) % 8;
    fill(r + 10, 64 * blocks, kind);
    return 1;
}

int gen_hash(unsigned char* r)
{
    uint64_t len = fin_u8(secp_f) % 2 ? rnd() % 300 : rnd() % (MAXLEN + 1);
    int kind = fin_u8(secp_f) % 7;
    std::vector<uint64_t> ch;
    uint64_t rest = len;
    while (rest > 0 && ch.size() + 1 < MAXCH) {
        uint64_t c = rnd() % 3 == 0 ? rnd() % (rest + 1) : rnd() % (rest < 130 ? rest + 1 : 130);
        ch.push_back(c);
        rest -= c;
    }
    ch.push_back(rest);
    put64(r, len);
    put64(r + 8, ch.size());
    for (size_t i = 0; i < ch.size(); ++i) put64(r + H_CH + 8 * i, ch[i]);
    r[H_ALIGN] = fin_u8(secp_f) % 8;
    fill(r + H_MSG, len, kind);
    return 1;
}

int d64_gen(int sub, unsigned char* r)
{
    if (!avail[sub_impl(sub)]) return 0;
    return sub < NIMPL ? gen_d64(r) : gen_hash(r);
}

void run_d64(const unsigned char* r, unsigned char* o)
{
    alignas(64) static unsigned char ibuf[64 * MAXBLOCKS + 16], obuf[32 * MAXBLOCKS + 16];
    uint64_t blocks = get64(r);
    if (blocks > MAXBLOCKS) blocks = MAXBLOCKS;
    size_t ia = r[8] % 8, oa = r[9] % 8, n = 32 * blocks;
    std::memcpy(ibuf + ia, r + 10, 64 * blocks);
    SHA256D64(obuf + oa, ibuf + ia, blocks);
    std::memcpy(o, obuf + oa, n);
    std::memcpy(o + n, obuf + oa, n);
}

void run_hash(const unsigned char* r, unsigned char* o)
{
    alignas(64) static unsigned char mbuf[MAXLEN + 16];
    uint64_t len = get64(r), nch = get64(r + 8);
    if (len > MAXLEN) len = MAXLEN;
    if (nch > MAXCH) nch = MAXCH;
    unsigned char* msg = mbuf + r[H_ALIGN] % 8;
    std::memcpy(msg, r + H_MSG, len);
    std::vector<uint64_t> ch(nch);
    size_t off = 0;
    CHash256 h;
    for (uint64_t i = 0; i < nch; ++i) {
        uint64_t c = get64(r + H_CH + 8 * i);
        if (c > len - off) c = len - off;
        ch[i] = c;
        h.Write(std::span<const unsigned char>{msg + off, c});
        off += c;
    }
    h.Finalize(std::span<unsigned char>{o, CHash256::OUTPUT_SIZE});
    std::span<const unsigned char> m{msg, len};
    uint256 h1 = Hash(m);
    std::memcpy(o + 32, h1.begin(), 32);
    size_t k = ch.empty() ? 0 : ch[0];
    uint256 h2 = Hash(m.first(k), m.subspan(k));
    std::memcpy(o + 64, h2.begin(), 32);
    std::memcpy(o + 96, o, 96);
}

void d64_run(int sub, const unsigned char* r, unsigned char* o)
{
    use(sub_impl(sub));
    if (sub < NIMPL) {
        run_d64(r, o);
    } else {
        run_hash(r, o);
    }
}

}

SECP_CPP_AREA_DEFINE(sha256d64, d64_subs, d64_init, d64_gen, d64_run)
