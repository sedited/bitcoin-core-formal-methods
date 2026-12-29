#include "cpp_area.h"

#include <crypto/sha256.h>
#include <pubkey.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <uint256.h>

#include <optional>
#include <span>
#include <utility>

namespace {

const unsigned char ORDER[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
                                 0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

const unsigned char PRIME[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                                 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

const sha256_implementation::UseImplementation IMPLS[3] = {
    sha256_implementation::STANDARD, sha256_implementation::USE_SSE4, sha256_implementation::USE_SSE4_AND_SHANI};

secp256k1_context* sctx;

unsigned u8() { return fin_u8(secp_f); }

void fillr(unsigned char* p, size_t n)
{
    for (size_t i = 0; i < n; ++i) p[i] = (unsigned char)u8();
}

void put64(unsigned char* p, uint64_t x)
{
    for (int i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

void add_small(unsigned char* out, const unsigned char* a, unsigned v)
{
    unsigned carry = v;
    for (int i = 31; i >= 0; --i) {
        unsigned d = a[i] + carry;
        out[i] = (unsigned char)d;
        carry = d >> 8;
    }
}

void rand_seckey(unsigned char* sk)
{
    fillr(sk, 32);
    if (!secp256k1_ec_seckey_verify(sctx, sk)) {
        sk[0] &= 0x7F;
        sk[31] |= 1;
    }
}

bool key_xonly(unsigned char* x32, secp256k1_xonly_pubkey* xo, unsigned char* sk, int* parity)
{
    secp256k1_keypair kp;
    rand_seckey(sk);
    if (!secp256k1_keypair_create(sctx, &kp, sk)) return false;
    if (!secp256k1_keypair_xonly_pub(sctx, xo, parity, &kp)) return false;
    return secp256k1_xonly_pubkey_serialize(sctx, x32, xo) != 0;
}

bool rand_xonly(unsigned char* x32, secp256k1_xonly_pubkey* xo)
{
    for (int t = 0; t < 16; ++t) {
        fillr(x32, 32);
        if (secp256k1_xonly_pubkey_parse(sctx, xo, x32)) return true;
    }
    unsigned char sk[32];
    return key_xonly(x32, xo, sk, nullptr);
}

bool small_xonly(unsigned char* x32, secp256k1_xonly_pubkey* xo)
{
    unsigned v = u8() % 64;
    for (int t = 0; t < 256; ++t, ++v) {
        memset(x32, 0, 32);
        x32[31] = (unsigned char)v;
        x32[30] = (unsigned char)(v >> 8);
        if (secp256k1_xonly_pubkey_parse(sctx, xo, x32)) return true;
    }
    return false;
}

void set_sha(unsigned char b) { SHA256AutoDetect(IMPLS[b % 3]); }

uint256 u256(const unsigned char* p)
{
    uint256 h;
    memcpy(h.begin(), p, 32);
    return h;
}

const struct secp_sub taproot_subs[] = {{"xadd", 96, 72}, {"create", 66, 56}, {"check", 98, 8}};

bool g_cal_taproot_drop_merkle_root = false;

void taproot_init()
{
    sctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    g_cal_taproot_drop_merkle_root = secp_cal_eq("taproot_drop_merkle_root") != 0;
}

int gen_xadd(unsigned char* r)
{
    unsigned char x32[32], sk[32];
    secp256k1_xonly_pubkey xo;
    unsigned char* tw = r + 64;
    int parity = 0;
    unsigned k = u8() % 14;
    if (!rand_xonly(x32, &xo)) return 0;
    fillr(tw, 32);
    switch (k) {
    case 4: add_small(tw, ORDER, u8() % 4); break;
    case 5: memset(tw, 0xFF, 32); break;
    case 6:
    case 11:
        if (!key_xonly(x32, &xo, sk, &parity)) return 0;
        memcpy(tw, sk, 32);
        if ((k == 6) == !parity && !secp256k1_ec_seckey_negate(sctx, tw)) return 0;
        break;
    case 7: memset(tw, 0, 32); break;
    case 8: {
        secp256k1_pubkey pk;
        rand_seckey(sk);
        if (!secp256k1_ec_pubkey_create(sctx, &pk, sk)) return 0;
        memcpy(&xo, &pk, 64);
        break;
    }
    case 9:
        if (!small_xonly(x32, &xo)) return 0;
        break;
    case 10:
        memcpy(tw, ORDER, 32);
        tw[31] -= (unsigned char)(1 + u8() % 2);
        break;
    case 12: memset(&xo, 0, 64); break;
    case 13:
        if (!key_xonly(x32, &xo, sk, &parity)) return 0;
        break;
    default: break;
    }
    memcpy(r, &xo, 64);
    return 1;
}

int gen_create(unsigned char* r)
{
    secp256k1_xonly_pubkey xo;
    unsigned char sk[32];
    switch (u8() % 11) {
    case 4: fillr(r, 32); break;
    case 5: add_small(r, PRIME, u8() % 4); break;
    case 6: memset(r, (u8() & 1) ? 0xFF : 0, 32); break;
    case 7:
        if (!small_xonly(r, &xo)) return 0;
        break;
    case 8:
        if (!rand_xonly(r, &xo)) return 0;
        r[u8() % 32] ^= (unsigned char)(1u << (u8() % 8));
        break;
    case 9:
        if (!key_xonly(r, &xo, sk, nullptr)) return 0;
        break;
    default:
        if (!rand_xonly(r, &xo)) return 0;
        break;
    }
    r[32] = (unsigned char)(u8() % 3);
    if (r[32] == 1) fillr(r + 33, 32);
    else memset(r + 33, 0, 32);
    r[65] = (unsigned char)(u8() % 3);
    return 1;
}

int gen_check(unsigned char* r)
{
    unsigned char ik[32], sk[32], mr[32];
    secp256k1_xonly_pubkey xo;
    unsigned k = u8();
    if (k % 2 ? !key_xonly(ik, &xo, sk, nullptr) : !rand_xonly(ik, &xo)) return 0;
    fillr(mr, 32);
    if ((k / 2) % 3 == 0) memset(mr, (k & 4) ? 0xFF : 0, 32);
    r[97] = (unsigned char)(u8() % 3);
    set_sha(r[97]);
    XOnlyPubKey ikey{std::span<const unsigned char>{ik, 32}};
    uint256 root = u256(mr);
    std::optional<std::pair<XOnlyPubKey, bool>> t = ikey.CreateTapTweak(&root);
    if (t && u8() % 4 != 0) {
        memcpy(r, t->first.begin(), 32);
        memcpy(r + 32, ik, 32);
        memcpy(r + 64, mr, 32);
        r[96] = t->second ? 1 : 0;
        switch (u8() % 7) {
        case 1: r[96] ^= 1; break;
        case 2: r[u8() % 32] ^= (unsigned char)(1u << (u8() % 8)); break;
        case 3: r[64 + u8() % 32] ^= (unsigned char)(1u << (u8() % 8)); break;
        case 4: r[32 + u8() % 32] ^= (unsigned char)(1u << (u8() % 8)); break;
        case 5: r[96] = (unsigned char)(2 + u8() % 254); break;
        case 6: memcpy(r, r + 32, 32); break;
        default: break;
        }
    } else {
        fillr(r, 97);
    }
    return 1;
}

int taproot_gen(int sub, unsigned char* r)
{
    if (sub == 0) return gen_xadd(r);
    if (sub == 1) return gen_create(r);
    return gen_check(r);
}

void taproot_run(int sub, const unsigned char* r, unsigned char* o)
{
    if (sub == 0) {
        secp256k1_xonly_pubkey xo;
        secp256k1_pubkey out;
        memcpy(&xo, r, 64);
        memset(&out, 0xAA, sizeof(out));
        int ret = secp256k1_xonly_pubkey_tweak_add(secp256k1_context_static, &out, &xo, r + 64);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, &out, 64);
        return;
    }
    if (sub == 1) {
        set_sha(r[65]);
        XOnlyPubKey key{std::span<const unsigned char>{r, 32}};
        uint256 mr = u256(r + 33);
        std::optional<std::pair<XOnlyPubKey, bool>> t = key.CreateTapTweak((r[32] == 0 || g_cal_taproot_drop_merkle_root) ? nullptr : &mr);
        if (!t) {
            put64(o, 0);
            put64(o + 48, 2);
            return;
        }
        put64(o, 1);
        memcpy(o + 8, t->first.begin(), 32);
        put64(o + 40, t->second ? 1 : 0);
        put64(o + 48, r[32] == 0 ? 2 : (t->first.CheckTapTweak(key, mr, t->second) ? 1 : 0));
        return;
    }
    set_sha(r[97]);
    XOnlyPubKey q{std::span<const unsigned char>{r, 32}};
    XOnlyPubKey internal{std::span<const unsigned char>{r + 32, 32}};
    put64(o, q.CheckTapTweak(internal, u256(r + 64), r[96] != 0) ? 1 : 0);
}

}

SECP_CPP_AREA_DEFINE(taproot, taproot_subs, taproot_init, taproot_gen, taproot_run)
