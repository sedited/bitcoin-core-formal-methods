#include "area.h"

static secp256k1_context *gctx;

static const unsigned char P_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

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

static void edge_key(unsigned char *x, int k) {
    memset(x, 0, 32);
    switch (k % 10) {
        case 0: break;
        case 1: x[31] = 1; break;
        case 2: memcpy(x, N_BE, 32); add_small_be(x, -1); break;
        case 3: memcpy(x, N_BE, 32); break;
        case 4: memcpy(x, N_BE, 32); add_small_be(x, 1); break;
        case 5: memset(x, 0xFF, 32); break;
        case 6: x[31] = 2; break;
        case 7: memcpy(x, P_BE, 32); break;
        default: fillr(x, 32); break;
    }
}

static void key32(unsigned char *x) {
    unsigned char s = fin_u8(secp_f);
    if (s % 3 == 0) edge_key(x, (s / 3) % 10);
    else fillr(x, 32);
}

static void enc64(unsigned char *e) {
    switch (fin_u8(secp_f) % 7) {
        case 0: memset(e, 0, 64); break;
        case 1: memset(e, 0xFF, 64); break;
        case 2: memcpy(e, P_BE, 32); fillr(e + 32, 32); break;
        case 3: fillr(e, 32); memcpy(e + 32, P_BE, 32); break;
        case 4: fillr(e, 32); memset(e + 32, 0, 32); break;
        default: fillr(e, 64); break;
    }
}

static int hash_x32(unsigned char *output, const unsigned char *x32, const unsigned char *ell_a64,
    const unsigned char *ell_b64, void *data) {
    (void)ell_a64;
    (void)ell_b64;
    (void)data;
    memcpy(output, x32, 32);
    return 1;
}

static int hash_fail(unsigned char *output, const unsigned char *x32, const unsigned char *ell_a64,
    const unsigned char *ell_b64, void *data) {
    (void)output;
    (void)x32;
    (void)ell_a64;
    (void)ell_b64;
    (void)data;
    return 0;
}

static const struct secp_sub xdh_subs[] = {{"xdh", 64 + 64 + 32 + 2, 40}};

static void xdh_init(void) { gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE); }

static int xdh_gen(int sub, unsigned char *r) {
    unsigned char s = fin_u8(secp_f), h = fin_u8(secp_f);
    (void)sub;
    r[160] = (unsigned char)(s == 0xFF ? fin_u8(secp_f) : s % 2);
    r[161] = (unsigned char)(h % 5 == 4 ? 1 : h % 13 == 3 ? 2 : 0);
    enc64(r);
    enc64(r + 64);
    key32(r + 128);
    return 1;
}

static void xdh_run(int sub, const unsigned char *r, unsigned char *o) {
    unsigned char out[32];
    int ret;
    (void)sub;
    memset(out, 0, 32);
    ret = secp256k1_ellswift_xdh(gctx, out, r, r + 64, r + 128, r[160],
        r[161] == 1 ? hash_x32 : r[161] == 2 ? hash_fail : secp256k1_ellswift_xdh_hash_function_bip324, NULL);
    put64(o, (uint64_t)(int64_t)ret);
    memcpy(o + 8, out, 32);
}

SECP_AREA_DEFINE(ell_xdh, xdh_subs, xdh_init, xdh_gen, xdh_run)
