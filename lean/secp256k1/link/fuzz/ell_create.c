#include "area.h"

#define FE_SZ 56
#define GE_SZ 120
#define SC_SZ 32
#define CTX_SZ 216
#define PRE_MAX 200

static secp256k1_context *gctx;

static const unsigned char P_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};

static const unsigned char N_BE[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

static const unsigned char GX_BE[32] = {
    0x79, 0xBE, 0x66, 0x7E, 0xF9, 0xDC, 0xBB, 0xAC, 0x55, 0xA0, 0x62, 0x95, 0xCE, 0x87, 0x0B, 0x07,
    0x02, 0x9B, 0xFC, 0xDB, 0x2D, 0xCE, 0x28, 0xD9, 0x59, 0xF2, 0x81, 0x5B, 0x16, 0xF8, 0x17, 0x98};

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
    for (i = 0; i < 5; ++i) put64(p + 8 * i, a->n[i]);
#ifdef VERIFY
    put64(p + 40, (uint64_t)(int64_t)a->magnitude);
    put64(p + 48, (uint64_t)(int64_t)a->normalized);
#else
    put64(p + 40, 0);
    put64(p + 48, 0);
#endif
}

static void put_fe_mag(unsigned char *p, const secp256k1_fe *a, int mag, int norm) {
    int i;
    for (i = 0; i < 5; ++i) put64(p + 8 * i, a->n[i]);
    put64(p + 40, (uint64_t)(int64_t)mag);
    put64(p + 48, (uint64_t)(int64_t)norm);
}

static void get_ge(secp256k1_ge *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + FE_SZ);
    r->infinity = (int)(int64_t)get64(p + 2 * FE_SZ);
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

static void put_ctx(unsigned char *p, const secp256k1_ecmult_gen_context *c, int seeded) {
    put_sc(p, &c->scalar_offset);
    put_fe_mag(p + SC_SZ, &c->ge_offset.x, 1, !seeded);
    put_fe_mag(p + SC_SZ + FE_SZ, &c->ge_offset.y, seeded ? 1 : 2, 0);
    put64(p + SC_SZ + 2 * FE_SZ, (uint64_t)(int64_t)c->ge_offset.infinity);
    put_fe_mag(p + SC_SZ + GE_SZ, &c->proj_blind, 1, !seeded);
    put64(p + SC_SZ + GE_SZ + FE_SZ, (uint64_t)(int64_t)c->built);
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

static void ctx_state(unsigned char *p) {
    secp256k1_context *c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    unsigned char seed[32];
    int unbuilt = fin_u8(secp_f) % 32 == 31;
    int k, seeded = 0, rounds = (int)(rnd() % 3);
    for (k = 0; k < rounds; ++k) {
        fillr(seed, 32);
        seeded = rnd() % 8 != 0;
        secp256k1_context_randomize(c, seeded ? seed : NULL);
    }
    put_ctx(p, &c->ecmult_gen_ctx, seeded);
    if (unbuilt) put64(p + SC_SZ + GE_SZ + FE_SZ, 0);
    secp256k1_context_destroy(c);
}

static void rand_x(unsigned char *x32) {
    secp256k1_fe x;
    int tries;
    for (tries = 0; tries < 64; ++tries) {
        fillr(x32, 32);
        secp256k1_fe_set_b32_mod(&x, x32);
        if (secp256k1_ge_x_on_curve_var(&x)) return;
    }
    memcpy(x32, GX_BE, 32);
}

static int pre_len(void) {
    int l;
    if (fin_u8(secp_f) == 0xFF) return (int)(rnd() % (PRE_MAX + 1));
    do {
        l = (int)(rnd() % (PRE_MAX + 1));
    } while (l % 64 > 51);
    return l;
}

static const struct secp_sub create_subs[] = {{"xell", 32 + 1 + PRE_MAX, 32 + FE_SZ}, {"create", CTX_SZ + 32 + 1 + 32, 72}};

static void create_init(void) { gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE); }

static int create_gen(int sub, unsigned char *r) {
    unsigned char s;
    if (sub == 0) {
        r[32] = (unsigned char)pre_len();
        rand_x(r);
        fillr(r + 33, PRE_MAX);
        return 1;
    }
    s = fin_u8(secp_f);
    ctx_state(r);
    key32(r + CTX_SZ);
    r[CTX_SZ + 32] = (unsigned char)(s % 4 != 3);
    fillr(r + CTX_SZ + 33, 32);
    if (s % 11 == 5) memset(r + CTX_SZ + 33, 0, 32);
    return 1;
}

static void create_run(int sub, const unsigned char *r, unsigned char *o) {
    if (sub == 0) {
        secp256k1_fe x, t;
        secp256k1_sha256 h;
        unsigned char u32[32];
        secp256k1_fe_set_b32_mod(&x, r);
        secp256k1_fe_normalize_var(&x);
        secp256k1_sha256_initialize(&h);
        secp256k1_sha256_write(&gctx->hash_ctx, &h, r + 33, r[32]);
        secp256k1_ellswift_xelligatorswift_var(gctx, u32, &t, &x, &h);
        memcpy(o, u32, 32);
        put_fe(o + 32, &t);
        return;
    }
    {
        unsigned char ell64[64];
        const unsigned char *p = r + CTX_SZ;
        int ret;
        get_ctx(&gctx->ecmult_gen_ctx, r);
        ret = secp256k1_ellswift_create(gctx, ell64, p, p[32] ? p + 33 : NULL);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, ell64, 64);
    }
}

SECP_AREA_DEFINE(ell_create, create_subs, create_init, create_gen, create_run)
