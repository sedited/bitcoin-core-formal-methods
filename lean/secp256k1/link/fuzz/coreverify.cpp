#define SECP_CPP_ASSERT_UNWINDS
#include "cpp_area.h"

#include <crypto/sha256.h>
#include <pubkey.h>
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
#include <uint256.h>

#include <cassert>
#include <cstdio>
#include <span>
#include <string>
#include <vector>

namespace {

struct Vec {
    const char *pk, *msg, *sig;
    int res;
};

const Vec VECS[] = {
    {"F9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9", "0000000000000000000000000000000000000000000000000000000000000000", "E907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA821525F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0", 1},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6896BD60EEAE296DB48A229FF71DFE071BDE413E6D43F917DC8DCF8C78DE33418906D11AC976ABCCB20B091292BFF4EA897EFCB639EA871CFA95F6DE339E4B0A", 1},
    {"DD308AFEC5777E13121FA72B9CC1B7CC0139715309B086C960E18FD969774EB8", "7E2D58D8B3BCDF1ABADEC7829054F90DDA9805AAB56C77333024B9D0A508B75C", "5831AAEED7B44BB74E5EAB94BA9D4294C49BCF2A60728D8B4C200F50DD313C1BAB745879A5AD954A72C45A91C3A51D3C7ADEA98D82F8481E0E1E03674A6F3FB7", 1},
    {"25D1DFF95105F5253C4022F628A996AD3A0D95FBF21D468A1B33F8C160D8F517", "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF", "7EB0509757E246F19449885651611CB965ECC1A187DD51B64FDA1EDC9637D5EC97582B9CB13DB3933705B32BA982AF5AF25FD78881EBB32771FC5922EFC66EA3", 1},
    {"D69C3509BB99E412E68B0FE8544E72837DFA30746D8BE2AA65975F29D22DC7B9", "4DF3C3F68FCC83B27E9D42C90431A72499F17875C81A599B566C9889B9696703", "00000000000000000000003B78CE563F89A0ED9414F5AA28AD0D96D6795F9C6376AFB1548AF603B3EB45C9F8207DEE1060CB71C04E80F593060B07D28308D7F4", 1},
    {"EEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E17776969E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "FFF97BD5755EEEA420453A14355235D382F6472F8568A18B2F057A14602975563CC27944640AC607CD107AE10923D9EF7A73C643E166BE5EBEAFA34B1AC553E2", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "1FA62E331EDBC21C394792D2AB1100A7B432B013DF3F6FF4F99FCB33E0E1515F28890B3EDB6E7189B630448B515CE4F8622A954CFE545735AAEA5134FCCDB2BD", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769961764B3AA9B2FFCB6EF947B6887A226E8D7C93E00C5ED0C1834FF0D0C2E6DA6", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "0000000000000000000000000000000000000000000000000000000000000000123DDA8328AF9C23A94C1FEECFD123BA4FB73476F0D594DCB65C6425BD186051", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "00000000000000000000000000000000000000000000000000000000000000017615FBAF5AE28864013C099742DEADB4DBA87F11AC6754F93780D5A1837CF197", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "4A298DACAE57395A15D0795DDBFD1DCB564DA82B0F269BC70A74F8220429BA1D69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F69E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
    {"DFF1D77F2A671C5F36183726DB2341BE58FEAE1DA2DECED843240F7B502BA659", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E177769FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 0},
    {"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC30", "243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89", "6CFF5C3BA86C69EA4B7376F31A9BCB4F74C1976089B2D9963DA2E5543E17776969E89B4C5564D00349106B8497785DD7D1D713A8AE82B32FA79D5F7FC407D39B", 0},
};

constexpr size_t NVEC{sizeof(VECS) / sizeof(VECS[0])};

constexpr size_t REC_ECDSA{204};
constexpr size_t REC_SCHNORR{128};
constexpr size_t REC_SABORT{145};
constexpr size_t REC_TWEAK{97};
constexpr size_t REC_VEC{129};
constexpr size_t MAXSIG{100};

enum Sub { ECDSA, SCHNORR, SABORT, TWEAK_GENERIC, TWEAK_SSE4, TWEAK_AVX2, TWEAK_SHANI, VECTORS };

const secp_sub coreverify_subs[] = {
    {"ecdsa", REC_ECDSA, 1},
    {"schnorr", REC_SCHNORR, 1},
    {"sabort", REC_SABORT, 1},
    {"tweak_generic", REC_TWEAK, 1},
    {"tweak_sse4", REC_TWEAK, 1},
    {"tweak_avx2", REC_TWEAK, 1},
    {"tweak_shani", REC_TWEAK, 1},
    {"vectors", REC_VEC, 2},
};

const unsigned char ORDER[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
                                 0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};
const unsigned char PRIME[32] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                                 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

secp256k1_context* sctx;
bool tweak_avail[4];

struct Impl {
    sha256_implementation::UseImplementation use;
    const char* want;
    const char* alt;
};

const Impl IMPLS[4] = {
    {sha256_implementation::STANDARD, "standard", nullptr},
    {sha256_implementation::USE_SSE4, "sse4(1way);sse41(4way)", nullptr},
    {sha256_implementation::USE_SSE4_AND_AVX2, "sse4(1way);sse41(4way);avx2(8way)", nullptr},
    {sha256_implementation::USE_SSE4_AND_SHANI, "x86_shani(1way;2way)", "arm_shani(1way;2way)"},
};

bool select_impl(int t)
{
    std::string got = SHA256AutoDetect(IMPLS[t].use);
    return got == IMPLS[t].want || (IMPLS[t].alt && got == IMPLS[t].alt);
}

unsigned char u8() { return fin_u8(secp_f); }

void fillr(unsigned char* p, size_t n)
{
    for (size_t i = 0; i < n; ++i) p[i] = u8();
}

int hexval(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return c - 'A' + 10;
}

size_t unhex(unsigned char* out, const char* h)
{
    size_t n = strlen(h) / 2;
    for (size_t i = 0; i < n; ++i) out[i] = (unsigned char)(hexval(h[2 * i]) * 16 + hexval(h[2 * i + 1]));
    return n;
}

void sub_be(unsigned char* out, const unsigned char* a, const unsigned char* b)
{
    int borrow = 0;
    for (int i = 31; i >= 0; --i) {
        int d = (int)a[i] - (int)b[i] - borrow;
        borrow = d < 0;
        out[i] = (unsigned char)(d + (borrow ? 256 : 0));
    }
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

struct DerOpt {
    int padR{0}, padS{0};
    int longSeq{0}, longR{0}, longS{0};
    int seqDelta{0};
    int garbage{0};
    bool negR{false};
};

size_t enc_len(unsigned char* out, size_t len, int longform)
{
    if (longform == 0 && len < 128) {
        out[0] = (unsigned char)len;
        return 1;
    }
    size_t k = 0;
    out[k++] = (unsigned char)(0x80 | (longform > 1 ? 2 : 1));
    if (longform > 1) out[k++] = 0;
    out[k++] = (unsigned char)len;
    return k;
}

size_t enc_int(unsigned char* out, const unsigned char* v, int pad, int longform, bool neg)
{
    unsigned char body[80];
    size_t b = 0, i = 0;
    while (i < 31 && v[i] == 0) ++i;
    for (int k = 0; k < pad; ++k) body[b++] = 0;
    if (!neg && (v[i] & 0x80)) body[b++] = 0;
    while (i < 32) body[b++] = v[i++];
    size_t k = 0;
    out[k++] = 0x02;
    k += enc_len(out + k, b, longform);
    memcpy(out + k, body, b);
    return k + b;
}

size_t der(unsigned char* out, const unsigned char* r, const unsigned char* s, const DerOpt& o)
{
    unsigned char content[200];
    size_t c = enc_int(content, r, o.padR, o.longR, o.negR);
    c += enc_int(content + c, s, o.padS, o.longS, false);
    unsigned char full[260];
    size_t k = 0;
    full[k++] = 0x30;
    k += enc_len(full + k, (size_t)((long)c + o.seqDelta) & 0xFF, o.longSeq);
    memcpy(full + k, content, c);
    k += c;
    for (int g = 0; g < o.garbage; ++g) full[k++] = u8();
    if (k > MAXSIG) k = MAXSIG;
    memcpy(out, full, k);
    return k;
}

void put_ecdsa(unsigned char* rec, const unsigned char* pub, size_t publen, const unsigned char* hash, const unsigned char* sig,
               size_t siglen)
{
    memset(rec, 0, REC_ECDSA);
    rec[0] = (unsigned char)publen;
    memcpy(rec + 1, pub, publen);
    memcpy(rec + 71, hash, 32);
    rec[103] = (unsigned char)siglen;
    memcpy(rec + 104, sig, siglen);
}

int gen_ecdsa(unsigned char* rec)
{
    unsigned char sk[32], msg[32], cmp[64], r[32], s[32], pub[70], sig[MAXSIG];
    size_t publen, siglen;
    int sel = u8() % 35;
    if (sel == 32) {
        publen = u8() % 69;
        siglen = u8() % 100;
        fillr(pub, publen);
        fillr(msg, 32);
        fillr(sig, siglen);
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    rand_seckey(sk);
    fillr(msg, 32);
    secp256k1_ecdsa_signature es;
    if (!secp256k1_ecdsa_sign(sctx, &es, msg, sk, nullptr, nullptr)) return 0;
    secp256k1_ecdsa_signature_serialize_compact(sctx, cmp, &es);
    memcpy(r, cmp, 32);
    memcpy(s, cmp + 32, 32);
    secp256k1_pubkey pk;
    if (!secp256k1_ec_pubkey_create(sctx, &pk, sk)) return 0;
    bool comp = rnd() & 1;
    publen = comp ? 33 : 65;
    secp256k1_ec_pubkey_serialize(sctx, pub, &publen, &pk, comp ? SECP256K1_EC_COMPRESSED : SECP256K1_EC_UNCOMPRESSED);
    DerOpt o;
    if (sel < 8) {
        if (sel == 0) {
            siglen = der(sig, r, s, o);
            sig[0] = 0x31;
            put_ecdsa(rec, pub, publen, msg, sig, siglen);
            return 1;
        }
        if (sel == 1) {
            siglen = der(sig, r, s, o);
            sig[2] = 0x03;
            put_ecdsa(rec, pub, publen, msg, sig, siglen);
            return 1;
        }
        if (sel == 2) {
            put_ecdsa(rec, pub, publen, msg, sig, 0);
            return 1;
        }
        if (sel == 3) {
            sig[0] = 0x30;
            put_ecdsa(rec, pub, publen, msg, sig, 1);
            return 1;
        }
        if (sel == 4) {
            sig[0] = 0x30;
            sig[1] = 0x81;
            sig[2] = 0x00;
            put_ecdsa(rec, pub, publen, msg, sig, 3);
            return 1;
        }
        if (sel == 5) {
            sig[0] = 0x30;
            sig[1] = 0x00;
            put_ecdsa(rec, pub, publen, msg, sig, 2);
            return 1;
        }
        if (sel == 6) {
            const unsigned char z0[8] = {0x30, 0x06, 0x02, 0x01, 0x00, 0x02, 0x01, 0x01};
            put_ecdsa(rec, pub, publen, msg, z0, sizeof(z0));
            return 1;
        }
        const unsigned char z1[8] = {0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x00};
        put_ecdsa(rec, pub, publen, msg, z1, sizeof(z1));
        return 1;
    }
    if (sel > 32) {
        if (sel == 33) {
            o.garbage = (int)(rnd() % 7);
            o.seqDelta = (int)(rnd() % 5) - 2;
        } else {
            msg[rnd() % 32] ^= 0x01;
            o.negR = rnd() & 1;
        }
        siglen = der(sig, r, s, o);
        if (rnd() % 8 == 0) sig[rnd() % siglen] ^= (unsigned char)(1u << (rnd() % 8));
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    switch (sel - 8) {
    case 0:
    case 1:
        break;
    case 2:
        publen = 65;
        secp256k1_ec_pubkey_serialize(sctx, pub, &publen, &pk, SECP256K1_EC_UNCOMPRESSED);
        pub[0] = (unsigned char)(0x06 | (pub[64] & 1));
        break;
    case 3:
        publen = 65;
        secp256k1_ec_pubkey_serialize(sctx, pub, &publen, &pk, SECP256K1_EC_UNCOMPRESSED);
        pub[0] = (unsigned char)(0x06 | (~pub[64] & 1));
        break;
    case 4:
        sub_be(s, ORDER, s);
        break;
    case 5:
        o.padR = (int)(rnd() % 4);
        o.padS = (int)(rnd() % 4);
        if (rnd() & 1) sub_be(s, ORDER, s);
        break;
    case 6:
        o.longSeq = (int)(rnd() % 3);
        o.longR = (int)(rnd() % 3);
        o.longS = (int)(rnd() % 3);
        break;
    case 7:
        o.garbage = 1 + (int)(rnd() % 8);
        break;
    case 8:
        o.seqDelta = (int)(rnd() % 7) - 3;
        if (rnd() % 4 == 0) o.seqDelta = (int)(rnd() % 256);
        break;
    case 9:
        if (rnd() & 1) add_small(r, ORDER, (unsigned)(rnd() % 3));
        else add_small(s, ORDER, (unsigned)(rnd() % 3));
        if (rnd() % 3 == 0) memset(rnd() & 1 ? r : s, 0xFF, 32);
        break;
    case 10: {
        size_t c = 0;
        unsigned char content[90];
        content[c++] = 0x02;
        content[c++] = 33;
        content[c++] = (unsigned char)(1 + rnd() % 255);
        memcpy(content + c, r, 32);
        c += 32;
        c += enc_int(content + c, s, 0, 0, false);
        if (rnd() & 1) {
            c = enc_int(content, r, 0, 0, false);
            content[c++] = 0x02;
            content[c++] = 33;
            content[c++] = (unsigned char)(1 + rnd() % 255);
            memcpy(content + c, s, 32);
            c += 32;
        }
        sig[0] = 0x30;
        sig[1] = (unsigned char)c;
        memcpy(sig + 2, content, c);
        siglen = c + 2;
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    case 11: {
        size_t c = 0;
        unsigned char content[90];
        int which = (int)(rnd() % 3);
        if (which == 1) {
            content[c++] = 0x02;
            content[c++] = 0;
        } else {
            c += enc_int(content + c, r, 0, 0, false);
        }
        if (which != 1 && (which == 2 || (rnd() & 1))) {
            content[c++] = 0x02;
            content[c++] = 0;
        } else {
            c += enc_int(content + c, s, 0, 0, false);
        }
        sig[0] = 0x30;
        sig[1] = (unsigned char)c;
        memcpy(sig + 2, content, c);
        put_ecdsa(rec, pub, publen, msg, sig, c + 2);
        return 1;
    }
    case 12:
        o.negR = true;
        r[0] |= 0x80;
        break;
    case 13: {
        siglen = der(sig, r, s, o);
        siglen = (size_t)(rnd() % siglen);
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    case 14:
        siglen = (size_t)(rnd() % (MAXSIG + 1));
        fillr(sig, siglen);
        if (siglen && (rnd() & 1)) sig[0] = 0x30;
        if (siglen > 2 && (rnd() & 1)) sig[2] = 0x02;
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    case 15:
        msg[rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8));
        break;
    case 16: {
        unsigned char sk2[32];
        rand_seckey(sk2);
        secp256k1_pubkey pk2;
        if (!secp256k1_ec_pubkey_create(sctx, &pk2, sk2)) return 0;
        publen = comp ? 33 : 65;
        secp256k1_ec_pubkey_serialize(sctx, pub, &publen, &pk2, comp ? SECP256K1_EC_COMPRESSED : SECP256K1_EC_UNCOMPRESSED);
        break;
    }
    case 18: {
        size_t base = publen, d = 1 + rnd() % 5;
        publen = (rnd() & 1) ? base + d : base - d;
        if (publen > 70) publen = 70;
        if (publen > base) fillr(pub + base, publen - base);
        break;
    }
    case 17: {
        publen = (size_t)(rnd() % 71);
        if (rnd() % 3 == 0) publen = (rnd() & 1) ? 33 : 65;
        unsigned char keep[65];
        memcpy(keep, pub, 65);
        fillr(pub, publen);
        if (publen && (rnd() & 1)) pub[0] = (unsigned char)(rnd() % 9);
        if (publen >= 33 && (rnd() % 3 == 0)) memcpy(pub + 1, keep + 1, publen < 65 ? publen - 1 : 64);
        break;
    }
    case 19:
        if (publen == 33) {
            add_small(pub + 1, PRIME, (unsigned)(rnd() % 8));
            if (rnd() & 1) memset(pub + 1, 0xFF, 32);
        } else if (rnd() & 1) {
            pub[33 + rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8));
        } else {
            add_small(rnd() & 1 ? pub + 1 : pub + 33, PRIME, (unsigned)(rnd() % 8));
        }
        break;
    case 20:
        memset(rnd() & 1 ? r : s, 0, 32);
        if (rnd() & 1) memset(r, 0, 32), memset(s, 0, 32);
        break;
    case 21: {
        siglen = der(sig, r, s, o);
        size_t pos = 1 + rnd() % (siglen - 1);
        sig[pos] = (unsigned char)(0x80 | (rnd() % 128));
        if (rnd() & 1) sig[pos] = (unsigned char)(0x81 + rnd() % 8);
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    case 22: {
        o.padR = (int)(rnd() % 3);
        o.padS = (int)(rnd() % 3);
        o.longR = (int)(rnd() % 3);
        o.longS = (int)(rnd() % 3);
        o.longSeq = (int)(rnd() % 3);
        o.garbage = (int)(rnd() % 4);
        if (rnd() & 1) sub_be(s, ORDER, s);
        break;
    }
    default: {
        siglen = der(sig, r, s, o);
        size_t pos = rnd() % siglen;
        sig[pos] ^= (unsigned char)(1u << (rnd() % 8));
        put_ecdsa(rec, pub, publen, msg, sig, siglen);
        return 1;
    }
    }
    siglen = der(sig, r, s, o);
    put_ecdsa(rec, pub, publen, msg, sig, siglen);
    return 1;
}

int gen_vector(size_t i, unsigned char* rec)
{
    unhex(rec, VECS[i].pk);
    unhex(rec + 32, VECS[i].msg);
    unhex(rec + 64, VECS[i].sig);
    return 1;
}

int gen_schnorr_case(int k, unsigned char* rec)
{
    unsigned char* pk = rec;
    unsigned char* msg = rec + 32;
    unsigned char* sig = rec + 64;
    if (k == 12) {
        fillr(rec, REC_SCHNORR);
        return 1;
    }
    unsigned char sk[32], aux[32];
    secp256k1_keypair kp;
    secp256k1_xonly_pubkey xo;
    rand_seckey(sk);
    fillr(msg, 32);
    fillr(aux, 32);
    if (!secp256k1_keypair_create(sctx, &kp, sk)) return 0;
    secp256k1_keypair_xonly_pub(sctx, &xo, nullptr, &kp);
    secp256k1_xonly_pubkey_serialize(sctx, pk, &xo);
    secp256k1_schnorrsig_sign32(sctx, sig, msg, &kp, aux);
    switch (k) {
    case 3: sig[rnd() % 64] ^= (unsigned char)(1u << (rnd() % 8)); break;
    case 4: msg[rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8)); break;
    case 5: add_small(sig, PRIME, (unsigned)(rnd() % 4)); break;
    case 6: add_small(sig + 32, ORDER, (unsigned)(rnd() % 4)); break;
    case 7: fillr(pk, 32); break;
    case 8: add_small(pk, PRIME, (unsigned)(rnd() % 4)); break;
    case 9: fillr(sig, 64); break;
    case 10: pk[rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8)); break;
    case 11: memset(rnd() & 1 ? sig : sig + 32, 0, 32); break;
    default: break;
    }
    return 1;
}

int gen_schnorr(unsigned char* rec)
{
    int k = u8() % (NVEC + 13);
    if (k < (int)NVEC) return gen_vector(k, rec);
    return gen_schnorr_case(k - NVEC, rec);
}

int gen_sabort(unsigned char* rec)
{
    unsigned char tmp[REC_SCHNORR];
    memset(tmp, 0, sizeof(tmp));
    if (!gen_schnorr_case(u8() % 12, tmp)) return 0;
    memcpy(rec, tmp, 64);
    int sel = u8() % 4;
    size_t len = (size_t)(rnd() % 81);
    if (sel == 1) len = 64;
    if (sel == 2) len = (rnd() & 1) ? 63 : 65;
    rec[64] = (unsigned char)len;
    memcpy(rec + 65, tmp + 64, 64);
    if (len > 64) fillr(rec + 65 + 64, len - 64);
    return 1;
}

int gen_tweak(unsigned char* rec)
{
    unsigned char* q = rec;
    unsigned char* internal = rec + 32;
    unsigned char* root = rec + 64;
    unsigned char sk[32];
    secp256k1_keypair kp;
    secp256k1_xonly_pubkey xo;
    rand_seckey(sk);
    if (!secp256k1_keypair_create(sctx, &kp, sk)) return 0;
    secp256k1_keypair_xonly_pub(sctx, &xo, nullptr, &kp);
    secp256k1_xonly_pubkey_serialize(sctx, internal, &xo);
    int k = u8() % 10;
    if (k == 1 || k == 6) memset(root, 0, 32);
    else fillr(root, 32);
    XOnlyPubKey ik{std::span<const unsigned char>{internal, 32}};
    uint256 mr{std::span<const unsigned char>{root, 32}};
    auto t = ik.CreateTapTweak(k == 6 ? nullptr : &mr);
    if (!t) {
        fillr(rec, REC_TWEAK);
        return 1;
    }
    memcpy(q, t->first.begin(), 32);
    rec[96] = (unsigned char)((t->second ? 1 : 0) | (u8() & 0xFE));
    switch (k) {
    case 2: rec[96] ^= 1; break;
    case 3: q[rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8)); break;
    case 4: fillr(internal, 32); break;
    case 5: fillr(rec, REC_TWEAK); break;
    case 7: add_small(internal, PRIME, (unsigned)(rnd() % 4)); break;
    case 8: root[rnd() % 32] ^= (unsigned char)(1u << (rnd() % 8)); break;
    default: break;
    }
    return 1;
}

void coreverify_init()
{
    sctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    for (int t = 0; t < 4; ++t) tweak_avail[t] = select_impl(t);
    SHA256AutoDetect(sha256_implementation::STANDARD);
}

int coreverify_gen(int sub, unsigned char* rec)
{
    switch (sub) {
    case ECDSA: return gen_ecdsa(rec);
    case SCHNORR: return gen_schnorr(rec);
    case SABORT: return gen_sabort(rec);
    case VECTORS: {
        size_t i = u8() % NVEC;
        gen_vector(i, rec);
        rec[128] = (unsigned char)VECS[i].res;
        return 1;
    }
    default:
        if (!tweak_avail[sub - TWEAK_GENERIC]) return 0;
        return gen_tweak(rec);
    }
}

void coreverify_run(int sub, const unsigned char* r, unsigned char* out)
{
    switch (sub) {
    case ECDSA: {
        CPubKey pk{std::span<const unsigned char>{r + 1, r[0]}};
        uint256 hash{std::span<const unsigned char>{r + 71, 32}};
        std::vector<unsigned char> sig(r + 104, r + 104 + r[103]);
        out[0] = pk.Verify(hash, sig) ? 1 : 0;
        break;
    }
    case SCHNORR: {
        XOnlyPubKey key{std::span<const unsigned char>{r, 32}};
        uint256 msg{std::span<const unsigned char>{r + 32, 32}};
        out[0] = key.VerifySchnorr(msg, std::span<const unsigned char>{r + 64, 64}) ? 1 : 0;
        break;
    }
    case SABORT: {
        XOnlyPubKey key{std::span<const unsigned char>{r, 32}};
        uint256 msg{std::span<const unsigned char>{r + 32, 32}};
        out[0] = key.VerifySchnorr(msg, std::span<const unsigned char>{r + 65, r[64]}) ? 1 : 0;
        break;
    }
    case VECTORS: {
        XOnlyPubKey key{std::span<const unsigned char>{r, 32}};
        uint256 msg{std::span<const unsigned char>{r + 32, 32}};
        out[0] = key.VerifySchnorr(msg, std::span<const unsigned char>{r + 64, 64}) ? 1 : 0;
        out[1] = out[0] == r[128] ? 1 : 0;
        break;
    }
    default: {
        if (!select_impl(sub - TWEAK_GENERIC)) secp_real_abort();
        XOnlyPubKey q{std::span<const unsigned char>{r, 32}};
        XOnlyPubKey internal{std::span<const unsigned char>{r + 32, 32}};
        uint256 root{std::span<const unsigned char>{r + 64, 32}};
        out[0] = q.CheckTapTweak(internal, root, (r[96] & 1) != 0) ? 1 : 0;
        SHA256AutoDetect(sha256_implementation::STANDARD);
        break;
    }
    }
}

}

SECP_CPP_AREA_DEFINE(coreverify, coreverify_subs, coreverify_init, coreverify_gen, coreverify_run)
