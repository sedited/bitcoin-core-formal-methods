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

static int hash_x(unsigned char *out, const unsigned char *x32, const unsigned char *y32, void *data) {
    (void)data;
    memcpy(out, x32, 32);
    out[0] ^= y32[31];
    return 1;
}

static int hash_fail(unsigned char *out, const unsigned char *x32, const unsigned char *y32, void *data) {
    (void)out;
    (void)x32;
    (void)y32;
    (void)data;
    return 0;
}

static const struct secp_sub ecdh_subs[] = {{"ecdh", 97, 48}};

static int g_cal_ecdh_force_default_hash = 0;

static void ecdh_init(void) {
    gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    g_cal_ecdh_force_default_hash = secp_cal_eq("ecdh_force_default_hash");
}

static int ecdh_gen(int sub, unsigned char *r) {
    (void)sub;
    mk_pubkey(r);
    key32(r + 64);
    r[96] = (unsigned char)(fin_u8(secp_f) % 5);
    return 1;
}

static void ecdh_run(int sub, const unsigned char *r, unsigned char *o) {
    secp256k1_pubkey pk;
    unsigned char out[32];
    int ret, h = r[96];
    (void)sub;
    memcpy(pk.data, r, 64);
    memset(out, 0xAA, 32);
    ret = secp256k1_ecdh(gctx, out, &pk, r + 64,
                         g_cal_ecdh_force_default_hash ? secp256k1_ecdh_hash_function_default
                         : h == 0   ? NULL
                         : h == 1 ? secp256k1_ecdh_hash_function_sha256
                         : h == 2 ? secp256k1_ecdh_hash_function_default
                         : h == 3 ? hash_x
                                  : hash_fail,
                         NULL);
    o[0] = 1;
    put64(o + 8, (uint64_t)(int64_t)ret);
    memcpy(o + 16, out, 32);
}

SECP_AREA_DEFINE(ecdh, ecdh_subs, ecdh_init, ecdh_gen, ecdh_run)
