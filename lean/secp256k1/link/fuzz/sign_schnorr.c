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

#define MSGMAX 100

static const uint32_t nonce_mid[8] = {
    0x46615b35ul, 0xf4bfbff7ul, 0x9f8dc671ul, 0x83627ab3ul, 0x60217180ul, 0x57358661ul, 0x21a29e54ul, 0x68b07b4cul};

static int hnonce;

static void mid_compression(uint32_t *s, const unsigned char *b, size_t n) {
    if (memcmp(s, nonce_mid, sizeof(nonce_mid)) == 0) hnonce = 1;
    secp256k1_sha256_transform(s, b, n);
}

static int nf_mode, nf_arg;

static int nonce_hard(unsigned char *nonce32, const unsigned char *msg, size_t msglen, const unsigned char *key32,
    const unsigned char *xonly_pk32, const unsigned char *algo, size_t algolen, void *data) {
    (void)msg;
    (void)msglen;
    (void)key32;
    (void)xonly_pk32;
    (void)algo;
    (void)algolen;
    (void)data;
    switch (nf_mode) {
        case 2: memset(nonce32, 0, 32); return 1;
        case 3: return 0;
        case 4: memcpy(nonce32, N_BE, 32); return 1;
        default: memcpy(nonce32, N_BE, 32); add_small_be(nonce32, nf_arg); return 1;
    }
}

static int nonce_wrap(unsigned char *nonce32, const unsigned char *msg, size_t msglen, const unsigned char *key32,
    const unsigned char *xonly_pk32, const unsigned char *algo, size_t algolen, void *data) {
    return nonce_function_bip340(nonce32, msg, msglen, key32, xonly_pk32, algo, algolen, data);
}

static const struct secp_sub schnorr_subs[] = {{"bipnonce", 2 + MSGMAX + 87 + 32, 40}, {"schnorr", CTX_SZ + 2 + MSGMAX + 72, 80}};

static int g_cal_schnorr_drop_aux = 0;

static void schnorr_init(void) {
    gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    secp256k1_context_set_sha256_compression(gctx, mid_compression);
    g_cal_schnorr_drop_aux = secp_cal_eq("schnorr_drop_aux");
}

static int schnorr_gen(int sub, unsigned char *r) {
    unsigned int len = fin_u8(secp_f) % (MSGMAX + 1);
    if (sub == 0) {
        unsigned char *q = r + 2 + MSGMAX;
        int tag;
        if (fin_u8(secp_f) % 4 == 0) len = 32;
        r[0] = (unsigned char)len;
        q[64] = (unsigned char)(fin_u8(secp_f) % 3);
        q[65] = (unsigned char)(fin_u8(secp_f) % 21);
        tag = fin_u8(secp_f) % 2;
        q[86] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(q);
        fillr(q + 32, 32);
        fillr(q + 87, 32);
        fillr(q + 66, 20);
        if (tag) memcpy(q + 66, "BIP0340/nonce", 13);
        fillr(r + 2, len);
        return 1;
    }
    {
        unsigned char *p = r + CTX_SZ;
        unsigned char *q = p + 2 + MSGMAX;
        if (fin_u8(secp_f) % 3 == 0) len = 32;
        p[0] = (unsigned char)len;
        q[32] = (unsigned char)(fin_u8(secp_f) % 10);
        q[33] = (unsigned char)(fin_u8(secp_f) % 5);
        q[34] = (unsigned char)(fin_u8(secp_f) % 2);
        q[35] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(q);
        ctx_state(r);
        fillr(q + 36, 32);
        fillr(p + 2, len < 32 ? 32 : len);
        memcpy(q + 68, schnorrsig_extraparams_magic, 4);
        if (q[32] == 8) q[68 + q[33] % 4] ^= (unsigned char)(1 << (q[33] % 8));
        return 1;
    }
}

static void schnorr_run(int sub, const unsigned char *r, unsigned char *o) {
    if (sub == 0) {
        unsigned char nonce[32];
        const unsigned char *q = r + 2 + MSGMAX;
        size_t len = r[0];
        int am = q[64], ret;
        memset(nonce, 0, 32);
        ret = nonce_function_bip340(nonce, r + 2, len, q, q + 32, am == 0 ? NULL : am == 1 ? bip340_algo : q + 66,
            am == 1 ? sizeof(bip340_algo) : q[65], (!g_cal_schnorr_drop_aux && q[86]) ? (void *)(q + 87) : NULL);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, nonce, 32);
        return;
    }
    {
        const unsigned char *p = r + CTX_SZ;
        const unsigned char *q = p + 2 + MSGMAX;
        size_t len = p[0];
        secp256k1_keypair kp;
        unsigned char sig[64];
        int ret, mode = q[32];
        get_ctx(&gctx->ecmult_gen_ctx, r);
        nf_mode = mode;
        nf_arg = q[33];
        if (!secp256k1_keypair_create(gctx, &kp, q) && !q[34]) {
            static const unsigned char one[32] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1};
            secp256k1_keypair_create(gctx, &kp, one);
            memcpy(kp.data, q, 32);
        }
        memset(sig, 0xAA, 64);
        hnonce = 0;
        if (mode == 0) {
            ret = secp256k1_schnorrsig_sign32(gctx, sig, p + 2, &kp, (!g_cal_schnorr_drop_aux && q[35]) ? q + 36 : NULL);
        } else if (mode == 1) {
            ret = secp256k1_schnorrsig_sign_custom(gctx, sig, p + 2, len, &kp, NULL);
        } else {
            secp256k1_schnorrsig_extraparams ep = SECP256K1_SCHNORRSIG_EXTRAPARAMS_INIT;
            ep.noncefp = mode == 9 ? nonce_wrap : mode == 7 ? secp256k1_nonce_function_bip340 : mode >= 6 ? NULL : nonce_hard;
            ep.ndata = (!g_cal_schnorr_drop_aux && q[35]) ? (void *)(q + 36) : NULL;
            memcpy(ep.magic, q + 68, 4);
            ret = secp256k1_schnorrsig_sign_custom(gctx, sig, p + 2, len, &kp, &ep);
        }
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, sig, 64);
        put64(o + 72, (uint64_t)hnonce);
    }
}

SECP_AREA_DEFINE(sign_schnorr, schnorr_subs, schnorr_init, schnorr_gen, schnorr_run)
