#include "area.h"

#define FE_SZ 56
#define GE_SZ 120
#define SC_SZ 32
#define CTX_SZ 216

static secp256k1_context *gctx;

static void put64(unsigned char *p, uint64_t x) {
    int i;
    for (i = 0; i < 8; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

static uint64_t get64(const unsigned char *p) {
    uint64_t x = 0;
    int i;
    for (i = 0; i < 8; ++i) x |= (uint64_t)p[i] << (8 * i);
    return x;
}

static void fillr(unsigned char *p, size_t n) {
    size_t i;
    for (i = 0; i < n; ++i) p[i] = fin_u8(secp_f);
}

static void get_fe(secp256k1_fe *r, const unsigned char *p) {
    int i;
    for (i = 0; i < 5; ++i) r->n[i] = get64(p + 8 * i);
#ifdef VERIFY
    r->magnitude = (int)(int64_t)get64(p + 40);
    r->normalized = (int)(int64_t)get64(p + 48);
#endif
}

static void put_fe(unsigned char *p, const secp256k1_fe *a) {
    int i;
#ifdef VERIFY
    for (i = 0; i < 5; ++i) put64(p + 8 * i, a->n[i]);
    put64(p + 40, (uint64_t)(int64_t)a->magnitude);
    put64(p + 48, (uint64_t)(int64_t)a->normalized);
#else
    secp256k1_fe t = *a;
    secp256k1_fe_normalize(&t);
    for (i = 0; i < 5; ++i) put64(p + 8 * i, t.n[i]);
    put64(p + 40, 1);
    put64(p + 48, 1);
#endif
}

static void get_ge(secp256k1_ge *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + FE_SZ);
    r->infinity = (int)(int64_t)get64(p + 2 * FE_SZ);
}

static void put_ge(unsigned char *p, const secp256k1_ge *a) {
    put_fe(p, &a->x);
    put_fe(p + FE_SZ, &a->y);
    put64(p + 2 * FE_SZ, (uint64_t)(int64_t)a->infinity);
}

static void get_sc(secp256k1_scalar *r, const unsigned char *p) {
    int i;
    for (i = 0; i < 4; ++i) r->d[i] = get64(p + 8 * i);
}

static void put_sc(unsigned char *p, const secp256k1_scalar *a) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, a->d[i]);
}

static void get_ctx(secp256k1_ecmult_gen_context *c, const unsigned char *p) {
    get_sc(&c->scalar_offset, p);
    get_ge(&c->ge_offset, p + SC_SZ);
    get_fe(&c->proj_blind, p + SC_SZ + GE_SZ);
    c->built = (int)(int64_t)get64(p + SC_SZ + GE_SZ + FE_SZ);
}

static void put_ctx(unsigned char *p, const secp256k1_ecmult_gen_context *c) {
    put_sc(p, &c->scalar_offset);
    put_ge(p + SC_SZ, &c->ge_offset);
    put_fe(p + SC_SZ + GE_SZ, &c->proj_blind);
    put64(p + SC_SZ + GE_SZ + FE_SZ, (uint64_t)(int64_t)c->built);
}

static const unsigned char P_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

static const unsigned char N_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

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
    switch (k % 14) {
        case 0: break;
        case 1: x[31] = 1; break;
        case 2: memcpy(x, P_BE, 32); add_small_be(x, -1); break;
        case 3: memcpy(x, P_BE, 32); break;
        case 4: memcpy(x, P_BE, 32); add_small_be(x, 1); break;
        case 5: memset(x, 0xFF, 32); break;
        case 6: memcpy(x, N_BE, 32); add_small_be(x, -1); break;
        case 7: memcpy(x, N_BE, 32); break;
        case 8: memcpy(x, N_BE, 32); add_small_be(x, 1); break;
        case 9: x[31] = 7; break;
        case 10: memcpy(x, N_BE, 32); x[0] = 0x7F; break;
        case 11: x[31] = 2; break;
        case 12: memcpy(x, N_BE, 32); add_small_be(x, -2); break;
        default: fillr(x, 32); break;
    }
}

static void key32(unsigned char *x) {
    unsigned char s = fin_u8(secp_f);
    if (s % 3 == 1) {
        edge32(x, (s / 3) % 14);
        return;
    }
    fillr(x, 32);
    if (!secp256k1_ec_seckey_verify(gctx, x)) {
        x[0] &= 0x7F;
        x[31] |= 1;
    }
}

static void ctx_state(unsigned char *p) {
    secp256k1_context *c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    unsigned char seed[32];
    int k, rounds = fin_u8(secp_f) % 3;
    for (k = 0; k < rounds; ++k) {
        fillr(seed, 32);
        secp256k1_context_randomize(c, (fin_u8(secp_f) % 8 == 0) ? NULL : seed);
    }
    put_ctx(p, &c->ecmult_gen_ctx);
    secp256k1_context_destroy(c);
}

static const struct secp_sub keys_subs[] = {{"pkcreate", CTX_SZ + 32, 72}, {"kpcreate", CTX_SZ + 32, 104}};

static void keys_init(void) { gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE); }

static int keys_gen(int sub, unsigned char *r) {
    (void)sub;
    key32(r + CTX_SZ);
    ctx_state(r);
    return 1;
}

static void keys_run(int sub, const unsigned char *r, unsigned char *o) {
    int ret;
    get_ctx(&gctx->ecmult_gen_ctx, r);
    if (sub == 0) {
        secp256k1_pubkey pk;
        ret = secp256k1_ec_pubkey_create(gctx, &pk, r + CTX_SZ);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, pk.data, 64);
    } else {
        secp256k1_keypair kp;
        ret = secp256k1_keypair_create(gctx, &kp, r + CTX_SZ);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, kp.data, 96);
    }
}

SECP_AREA_DEFINE(sign_keys, keys_subs, keys_init, keys_gen, keys_run)
