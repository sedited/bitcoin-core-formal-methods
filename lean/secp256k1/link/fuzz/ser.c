#include "area.h"

static secp256k1_context *gctx;

static const unsigned char N_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

static void put64(unsigned char *p, uint64_t x) {
    int i;
    for (i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

static void fillr(unsigned char *p, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) p[i] = fin_u8(secp_f);
}

static void add_small_be(unsigned char *x, int d) {
    int i, c = d;
    for (i = 31; i >= 0 && c != 0; --i) {
        int v = x[i] + c;
        x[i] = (unsigned char)(v & 0xFF);
        c = v >> 8;
        if (v < 0) c = -1;
    }
}

static void edge32(unsigned char *x, int k) {
    memset(x, 0, 32);
    switch (k % 12) {
        case 0: break;
        case 1: x[31] = 1; break;
        case 2: x[31] = 0x80; break;
        case 3: x[0] = 0x80; break;
        case 4: x[0] = 0x7F; memset(x + 1, 0xFF, 31); break;
        case 5: memset(x, 0xFF, 32); break;
        case 6: memcpy(x, N_BE, 32); add_small_be(x, -1); break;
        case 7: memcpy(x, N_BE, 32); break;
        case 8: memcpy(x, N_BE, 32); add_small_be(x, 1); break;
        case 9: x[1] = 0x80; break;
        case 10: x[1] = 0x7F; x[31] = 3; break;
        default: fillr(x, 32); break;
    }
}

static void key32(unsigned char *x) {
    unsigned char s = fin_u8(secp_f);
    if (s % 3 == 0) edge32(x, (s / 3) % 12);
    else fillr(x, 32);
}

static void valid_key(unsigned char *x) {
    fillr(x, 32);
    if (!secp256k1_ec_seckey_verify(gctx, x)) {
        x[0] &= 0x7F;
        x[31] |= 1;
    }
}

static void scalar32(unsigned char *x) {
    key32(x);
    while (memcmp(x, N_BE, 32) >= 0) x[0] >>= 1;
}

static void mk_pubkey(unsigned char *out64) {
    unsigned char k[32];
    unsigned char s = fin_u8(secp_f);
    secp256k1_pubkey pk;
    if (s % 17 == 5) {
        memset(out64, 0, 64);
        return;
    }
    if (s % 5 == 0) {
        memset(k, 0, 32);
        k[31] = (unsigned char)(1 + s % 3);
        if (s % 10 == 0) {
            memcpy(k, N_BE, 32);
            add_small_be(k, -1);
        }
    } else {
        valid_key(k);
    }
    secp256k1_ec_pubkey_create(gctx, &pk, k);
    memcpy(out64, pk.data, 64);
}

enum { M_DER, M_COMPACT, M_RECCOMPACT, M_PKSER, M_PKCMP, M_XFROM, M_KPXPUB, M_XSER, M_NEGATE, M_SKTWEAK, M_PKTWEAK, M_KPTWEAK };

static const struct secp_sub ser_subs[] = {
    {"der", 65, 88},     {"compact", 64, 64}, {"reccompact", 65, 72}, {"pkser", 66, 96},
    {"pkcmp", 128, 16},  {"xfrom", 64, 88},   {"kpxpub", 96, 88},     {"xser", 64, 48},
    {"negate", 32, 40},  {"sktweak", 64, 40}, {"pktweak", 96, 80},    {"kptweak", 128, 112}};

static void ser_init(void) { gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE); }

static void gen_sig(int sub, unsigned char *r) {
    unsigned char c[64];
    secp256k1_ecdsa_signature sig;
    scalar32(c);
    scalar32(c + 32);
    secp256k1_ecdsa_signature_parse_compact(gctx, &sig, c);
    memcpy(r, sig.data, 64);
    if (sub == M_DER) r[64] = (unsigned char)((rnd() % 4 == 0) ? (rnd() % 73) : 72);
    if (sub == M_RECCOMPACT) r[64] = (unsigned char)(rnd() % 4);
}

static void gen_kp(int sub, unsigned char *r) {
    unsigned char k[32];
    secp256k1_keypair kp;
    int retry = fin_u8(secp_f) % 2;
    key32(k);
    memset(kp.data, 0, 96);
    if (!secp256k1_keypair_create(gctx, &kp, k) && retry) {
        valid_key(k);
        secp256k1_keypair_create(gctx, &kp, k);
    }
    memcpy(r, kp.data, 96);
    if (sub == M_KPTWEAK) {
        key32(r + 96);
        if (fin_u8(secp_f) % 7 == 1 && (kp.data[32] | kp.data[33])) {
            secp256k1_scalar s;
            secp256k1_xonly_pubkey xo;
            int of, parity = 0;
            secp256k1_scalar_set_b32(&s, kp.data, &of);
            secp256k1_keypair_xonly_pub(gctx, &xo, &parity, &kp);
            if (!parity) secp256k1_scalar_negate(&s, &s);
            secp256k1_scalar_get_b32(r + 96, &s);
        }
    }
}

static void gen_sktweak(unsigned char *r) {
    key32(r);
    key32(r + 32);
    if (fin_u8(secp_f) % 7 == 1) {
        secp256k1_scalar s;
        int of;
        secp256k1_scalar_set_b32(&s, r, &of);
        secp256k1_scalar_negate(&s, &s);
        secp256k1_scalar_get_b32(r + 32, &s);
    }
}

static void gen_pktweak(unsigned char *r) {
    unsigned char k[32];
    secp256k1_pubkey pk;
    unsigned char s = fin_u8(secp_f);
    if (s % 17 == 5) {
        memset(r, 0, 64);
        fillr(r + 64, 32);
        return;
    }
    valid_key(k);
    secp256k1_ec_pubkey_create(gctx, &pk, k);
    memcpy(r, pk.data, 64);
    key32(r + 64);
    if (s % 7 == 1) {
        secp256k1_scalar sc;
        int of;
        secp256k1_scalar_set_b32(&sc, k, &of);
        secp256k1_scalar_negate(&sc, &sc);
        secp256k1_scalar_get_b32(r + 64, &sc);
    }
}

static int ser_gen(int sub, unsigned char *r) {
    switch (sub) {
        case M_DER:
        case M_COMPACT:
        case M_RECCOMPACT: gen_sig(sub, r); break;
        case M_PKSER:
            mk_pubkey(r);
            r[64] = (unsigned char)(rnd() % 2);
            r[65] = (unsigned char)((rnd() % 5 == 0) ? (rnd() % 70) : 65);
            break;
        case M_PKCMP:
            mk_pubkey(r);
            if (rnd() % 4 == 0) memcpy(r + 64, r, 64);
            else mk_pubkey(r + 64);
            break;
        case M_XFROM: mk_pubkey(r); break;
        case M_XSER:
            mk_pubkey(r);
            if (r[0] | r[1]) {
                secp256k1_pubkey pk;
                secp256k1_xonly_pubkey xo;
                memcpy(pk.data, r, 64);
                secp256k1_xonly_pubkey_from_pubkey(gctx, &xo, NULL, &pk);
                memcpy(r, xo.data, 64);
            }
            break;
        case M_KPXPUB:
        case M_KPTWEAK: gen_kp(sub, r); break;
        case M_NEGATE: key32(r); break;
        case M_SKTWEAK: gen_sktweak(r); break;
        default: gen_pktweak(r); break;
    }
    return 1;
}

static void put_ret(unsigned char *o, int ret) {
    o[0] = 1;
    put64(o + 8, (uint64_t)(int64_t)ret);
}

static void ser_run(int sub, const unsigned char *r, unsigned char *o) {
    switch (sub) {
        case M_DER: {
            secp256k1_ecdsa_signature sig;
            unsigned char out[72];
            size_t len = r[64];
            int ret;
            memcpy(sig.data, r, 64);
            memset(out, 0, 72);
            ret = secp256k1_ecdsa_signature_serialize_der(gctx, out, &len, &sig);
            put64(o, (uint64_t)(int64_t)ret);
            put64(o + 8, (uint64_t)len);
            if (ret) memcpy(o + 16, out, len);
            break;
        }
        case M_COMPACT: {
            secp256k1_ecdsa_signature sig;
            memcpy(sig.data, r, 64);
            secp256k1_ecdsa_signature_serialize_compact(gctx, o, &sig);
            break;
        }
        case M_RECCOMPACT: {
            secp256k1_ecdsa_recoverable_signature sig;
            int recid = -1;
            memcpy(sig.data, r, 65);
            secp256k1_ecdsa_recoverable_signature_serialize_compact(gctx, o, &recid, &sig);
            put64(o + 64, (uint64_t)(int64_t)recid);
            break;
        }
        case M_PKSER: {
            secp256k1_pubkey pk;
            unsigned char out[65];
            size_t len = r[65];
            int ret;
            memcpy(pk.data, r, 64);
            memset(out, 0, 65);
            ret = secp256k1_ec_pubkey_serialize(gctx, out, &len, &pk, r[64] ? SECP256K1_EC_COMPRESSED : SECP256K1_EC_UNCOMPRESSED);
            put_ret(o, ret);
            put64(o + 16, (uint64_t)len);
            memcpy(o + 24, out, len);
            break;
        }
        case M_PKCMP: {
            secp256k1_pubkey a, b;
            int c;
            memcpy(a.data, r, 64);
            memcpy(b.data, r + 64, 64);
            c = secp256k1_ec_pubkey_cmp(gctx, &a, &b);
            put_ret(o, c);
            break;
        }
        case M_XFROM: {
            secp256k1_pubkey pk;
            secp256k1_xonly_pubkey xo;
            int parity = -1, ret;
            memcpy(pk.data, r, 64);
            memset(xo.data, 0, 64);
            ret = secp256k1_xonly_pubkey_from_pubkey(gctx, &xo, &parity, &pk);
            put_ret(o, ret);
            memcpy(o + 16, xo.data, 64);
            put64(o + 80, (uint64_t)(int64_t)parity);
            break;
        }
        case M_KPXPUB: {
            secp256k1_keypair kp;
            secp256k1_xonly_pubkey xo;
            int parity = -1, ret;
            memcpy(kp.data, r, 96);
            ret = secp256k1_keypair_xonly_pub(gctx, &xo, &parity, &kp);
            put_ret(o, ret);
            memcpy(o + 16, xo.data, 64);
            put64(o + 80, (uint64_t)(int64_t)parity);
            break;
        }
        case M_XSER: {
            secp256k1_xonly_pubkey xo;
            unsigned char out[32];
            int ret;
            memcpy(xo.data, r, 64);
            ret = secp256k1_xonly_pubkey_serialize(gctx, out, &xo);
            put_ret(o, ret);
            memcpy(o + 16, out, 32);
            break;
        }
        case M_NEGATE:
        case M_SKTWEAK: {
            unsigned char k[32];
            int ret;
            memcpy(k, r, 32);
            ret = sub == M_NEGATE ? secp256k1_ec_seckey_negate(gctx, k) : secp256k1_ec_seckey_tweak_add(gctx, k, r + 32);
            put64(o, (uint64_t)(int64_t)ret);
            memcpy(o + 8, k, 32);
            break;
        }
        case M_PKTWEAK: {
            secp256k1_pubkey pk;
            int ret;
            memcpy(pk.data, r, 64);
            ret = secp256k1_ec_pubkey_tweak_add(gctx, &pk, r + 64);
            put_ret(o, ret);
            memcpy(o + 16, pk.data, 64);
            break;
        }
        default: {
            secp256k1_keypair kp;
            int ret;
            memcpy(kp.data, r, 96);
            ret = secp256k1_keypair_xonly_tweak_add(gctx, &kp, r + 96);
            put_ret(o, ret);
            memcpy(o + 16, kp.data, 96);
            break;
        }
    }
}

SECP_AREA_DEFINE(ser, ser_subs, ser_init, ser_gen, ser_run)
