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

static int hcount;

static void count_compression(uint32_t *s, const unsigned char *b, size_t n) {
    hcount++;
    secp256k1_sha256_transform(s, b, n);
}

static int nf_mode, nf_arg;

static int nonce_crafted(unsigned char *nonce32, const unsigned char *msg32, const unsigned char *key32,
    const unsigned char *algo16, void *data, unsigned int counter) {
    switch (nf_mode) {
        case 2:
            if (counter < (unsigned int)nf_arg) {
                memset(nonce32, (counter % 2) ? 0xFF : 0, 32);
                if (counter % 4 == 3) memcpy(nonce32, N_BE, 32);
                return 1;
            }
            return nonce_function_rfc6979(nonce32, msg32, key32, algo16, data, counter - (unsigned int)nf_arg);
        case 3:
            if (counter >= (unsigned int)nf_arg) return 0;
            memset(nonce32, 0, 32);
            return 1;
        default:
            memset(nonce32, 0, 32);
            nonce32[28] = (unsigned char)((counter + (unsigned int)nf_arg) >> 24);
            nonce32[29] = (unsigned char)((counter + (unsigned int)nf_arg) >> 16);
            nonce32[30] = (unsigned char)((counter + (unsigned int)nf_arg) >> 8);
            nonce32[31] = (unsigned char)(counter + (unsigned int)nf_arg);
            return 1;
    }
}

static const struct secp_sub ecdsa_subs[] = {
    {"nonce", 117, 40}, {"sigsign", CTX_SZ + 96, 80}, {"sign", CTX_SZ + 99, 88}, {"signrec", CTX_SZ + 99, 88},
    {"seckey", 32, 8}};

static int g_cal_ecdsa_drop_extra_entropy = 0;

static void ecdsa_init(void) {
    gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    secp256k1_context_set_sha256_compression(gctx, count_compression);
    g_cal_ecdsa_drop_extra_entropy = secp_cal_eq("ecdsa_drop_extra_entropy");
}

static void sc_valid(secp256k1_scalar *s) {
    unsigned char b[32];
    int of;
    key32(b);
    secp256k1_scalar_set_b32(s, b, &of);
}

static int ecdsa_gen(int sub, unsigned char *r) {
    if (sub == 0) {
        unsigned int c;
        r[64] = (unsigned char)(fin_u8(secp_f) % 4);
        c = (fin_u8(secp_f) % 5 == 0) ? (unsigned int)(rnd() % 1000) : (unsigned int)(fin_u8(secp_f) % 4);
        r[113] = (unsigned char)c;
        r[114] = (unsigned char)(c >> 8);
        key32(r);
        key32(r + 32);
        fillr(r + 65, 48);
        return 1;
    }
    if (sub == 1) {
        secp256k1_scalar a;
        sc_valid(&a);
        put_sc(r + CTX_SZ, &a);
        sc_valid(&a);
        put_sc(r + CTX_SZ + 32, &a);
        sc_valid(&a);
        put_sc(r + CTX_SZ + 64, &a);
        ctx_state(r);
        return 1;
    }
    if (sub == 2 || sub == 3) {
        unsigned char *p = r + CTX_SZ;
        p[64] = (unsigned char)(fin_u8(secp_f) % 5);
        p[65] = (unsigned char)(fin_u8(secp_f) % 12);
        p[66] = (unsigned char)(fin_u8(secp_f) % 2);
        key32(p + 32);
        key32(p);
        ctx_state(r);
        fillr(p + 67, 32);
        return 1;
    }
    key32(r);
    return 1;
}

static void ecdsa_run(int sub, const unsigned char *r, unsigned char *o) {
    if (sub == 0) {
        unsigned char nonce[32];
        int ret;
        memset(nonce, 0, 32);
        ret = nonce_function_rfc6979(nonce, r, r + 32, (r[64] & 1) ? r + 65 : NULL,
            (!g_cal_ecdsa_drop_extra_entropy && (r[64] & 2)) ? (void *)(r + 81) : NULL,
            (unsigned int)r[113] | (unsigned int)r[114] << 8 | (unsigned int)r[115] << 16 | (unsigned int)r[116] << 24);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, nonce, 32);
        return;
    }
    if (sub == 4) {
        put64(o, (uint64_t)(int64_t)secp256k1_ec_seckey_verify(gctx, r));
        return;
    }
    get_ctx(&gctx->ecmult_gen_ctx, r);
    if (sub == 1) {
        secp256k1_scalar sec, msg, non, sr, ss;
        int recid = 0, ret;
        get_sc(&sec, r + CTX_SZ);
        get_sc(&msg, r + CTX_SZ + 32);
        get_sc(&non, r + CTX_SZ + 64);
        ret = secp256k1_ecdsa_sig_sign(&gctx->ecmult_gen_ctx, &sr, &ss, &sec, &msg, &non, &recid);
        put64(o, (uint64_t)(int64_t)ret);
        put_sc(o + 8, &sr);
        put_sc(o + 40, &ss);
        put64(o + 72, (uint64_t)(int64_t)recid);
        return;
    }
    {
        const unsigned char *p = r + CTX_SZ;
        secp256k1_nonce_function nf;
        int ret;
        nf_mode = p[64];
        nf_arg = p[65];
        nf = nf_mode == 0 ? NULL : nf_mode == 1 ? secp256k1_nonce_function_rfc6979 : nonce_crafted;
        hcount = 0;
        if (sub == 2) {
            secp256k1_ecdsa_signature sig;
            ret = secp256k1_ecdsa_sign(gctx, &sig, p, p + 32, nf, (!g_cal_ecdsa_drop_extra_entropy && p[66]) ? p + 67 : NULL);
            put64(o, (uint64_t)(int64_t)ret);
            memcpy(o + 8, sig.data, 64);
        } else {
            secp256k1_ecdsa_recoverable_signature sig;
            ret = secp256k1_ecdsa_sign_recoverable(gctx, &sig, p, p + 32, nf, (!g_cal_ecdsa_drop_extra_entropy && p[66]) ? p + 67 : NULL);
            put64(o, (uint64_t)(int64_t)ret);
            memcpy(o + 8, sig.data, 65);
        }
        put64(o + 80, (uint64_t)(hcount != 0));
    }
}

SECP_AREA_DEFINE(sign_ecdsa, ecdsa_subs, ecdsa_init, ecdsa_gen, ecdsa_run)
