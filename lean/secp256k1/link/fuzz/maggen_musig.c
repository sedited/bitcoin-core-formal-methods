#include "area.h"

#define FE_SZ 56
#define GE_SZ 120
#define GEJ_SZ 176
#define SC_SZ 32
#define CTX_SZ 216
#define MAXN 8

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

static void get_fe(secp256k1_fe *r, const unsigned char *p) {
    int i;
    for (i = 0; i < 5; ++i) r->n[i] = get64(p + 8 * i);
#ifdef VERIFY
    r->magnitude = (int)(int64_t)get64(p + 40);
    r->normalized = (int)(int64_t)get64(p + 48);
#endif
}

static void put_fe_full(unsigned char *p, const secp256k1_fe *a, int mag, int norm) {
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

static void put_ctx_gen(unsigned char *p, const secp256k1_ecmult_gen_context *c, int seeded) {
    put_sc(p, &c->scalar_offset);
    put_fe_full(p + SC_SZ, &c->ge_offset.x, 1, !seeded);
    put_fe_full(p + SC_SZ + FE_SZ, &c->ge_offset.y, seeded ? 1 : 2, 0);
    put64(p + SC_SZ + 2 * FE_SZ, (uint64_t)(int64_t)c->ge_offset.infinity);
    put_fe_full(p + SC_SZ + GE_SZ, &c->proj_blind, 1, !seeded);
    put64(p + SC_SZ + GE_SZ + FE_SZ, (uint64_t)(int64_t)c->built);
}

#define CACHE_SZ 197
#define MN_SR CTX_SZ
#define MN_SK (MN_SR + 32)
#define MN_PK (MN_SK + 32)
#define MN_MSG (MN_PK + 64)
#define MN_EXTRA (MN_MSG + 32)
#define MN_CACHE (MN_EXTRA + 32)
#define MN_FLAGS (MN_CACHE + 200)
#define MNONCE_IN (MN_FLAGS + 32)
#define MNONCE_OUT (8 + 132 + 132 + 32)
#define MKEY_IN (24 + MAXN * 64)
#define MKEY_OUT (8 + 64 + CACHE_SZ)

static secp256k1_context *mctx, *gctx;

static void rnd_bytes(unsigned char *p, int n) {
    int i;
    uint64_t x = 0;
    for (i = 0; i < n; ++i) {
        if (i % 8 == 0) x = rnd();
        p[i] = (unsigned char)(x >> (8 * (i % 8)));
    }
}

static void rnd_seckey(unsigned char *sk) {
    int k;
    for (k = 0; k < 64; ++k) {
        rnd_bytes(sk, 32);
        if (secp256k1_ec_seckey_verify(secp256k1_context_static, sk)) return;
    }
    memset(sk, 0, 32);
    sk[31] = 1;
}

static void rnd_pubkey(unsigned char *data) {
    unsigned char sk[32];
    secp256k1_pubkey pk;
    uint64_t sel = rnd() % 32;
    if (sel == 31) {
        memset(data, 0, 64);
        return;
    }
    if (sel == 30) {
        rnd_bytes(data, 64);
        return;
    }
    rnd_seckey(sk);
    secp256k1_ec_pubkey_create(gctx, &pk, sk);
    memcpy(data, pk.data, 64);
}

static void gen_cache(unsigned char *cache, const unsigned char *pk, uint64_t m) {
    secp256k1_pubkey pks[4];
    const secp256k1_pubkey *pp[4];
    secp256k1_musig_keyagg_cache c;
    int n = 1 + (int)(m % 4), i;
    uint64_t sel = (m >> 2) % 16;
    for (i = 0; i < n; ++i) {
        unsigned char sk[32];
        if (i == 0) memcpy(pks[i].data, pk, 64);
        else {
            rnd_seckey(sk);
            secp256k1_ec_pubkey_create(gctx, &pks[i], sk);
        }
        pp[i] = &pks[i];
    }
    if (sel == 15 || secp256k1_is_zero_array(pk, 32) || !secp256k1_musig_pubkey_agg(secp256k1_context_static, NULL, &c, pp, (size_t)n)) {
        rnd_bytes(cache, CACHE_SZ);
        if ((m >> 6) & 1) memcpy(cache, "\xf4\xad\xbb\xdf", 4);
        return;
    }
    memcpy(cache, c.data, CACHE_SZ);
    if (sel == 14) cache[(m >> 7) % 4] ^= (unsigned char)(1 + (m >> 9) % 255);
    if (sel == 13) cache[4 + (m >> 7) % (CACHE_SZ - 4)] ^= (unsigned char)(1 + (m >> 17) % 255);
}

static void gen_mnonce(unsigned char *rec) {
    secp256k1_context *c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    unsigned char seed[32], sk[32];
    secp256k1_pubkey pk;
    uint64_t m = rnd(), mc = rnd(), sel;
    int seeded = (int)(m & 1);
    rnd_bytes(seed, 32);
    if (seeded) secp256k1_context_randomize(c, seed);
    put_ctx_gen(rec, &c->ecmult_gen_ctx, seeded);
    if ((m >> 1) % 32 == 31) put64(rec + SC_SZ + GE_SZ + FE_SZ, 0);
    rnd_bytes(rec + MN_SR, 32);
    if ((m >> 6) % 16 == 15) memset(rec + MN_SR, 0, 32);
    rnd_seckey(sk);
    secp256k1_ec_pubkey_create(gctx, &pk, sk);
    memcpy(rec + MN_PK, pk.data, 64);
    sel = (m >> 10) % 32;
    if (sel == 31) rnd_pubkey(rec + MN_PK);
    else if (sel == 30) memset(rec + MN_PK, 0, 64);
    sel = (m >> 15) % 16;
    if (sel == 15) memset(sk, 0, 32);
    else if (sel == 14) memset(sk, 0xff, 32);
    else if (sel == 13) rnd_bytes(sk, 32);
    else if (sel == 12) rnd_seckey(sk);
    memcpy(rec + MN_SK, sk, 32);
    rnd_bytes(rec + MN_MSG, 32);
    rnd_bytes(rec + MN_EXTRA, 32);
    memset(rec + MN_CACHE, 0, 200);
    put64(rec + MN_FLAGS, (uint64_t)((m >> 19) % 8 != 7));
    put64(rec + MN_FLAGS + 8, (m >> 22) & 1);
    put64(rec + MN_FLAGS + 16, (m >> 23) & 1);
    put64(rec + MN_FLAGS + 24, (m >> 24) & 1);
    if ((m >> 23) & 1) gen_cache(rec + MN_CACHE, rec + MN_PK, mc);
    secp256k1_context_destroy(c);
}

static int g_cal_musig_drop_seckey = 0;

static void run_mnonce(const unsigned char *rec, unsigned char *res) {
    secp256k1_musig_secnonce secnonce;
    secp256k1_musig_pubnonce pubnonce;
    secp256k1_musig_keyagg_cache cache;
    secp256k1_pubkey pk;
    unsigned char secrand[32];
    int ret;
    get_ctx(&mctx->ecmult_gen_ctx, rec);
    memcpy(secrand, rec + MN_SR, 32);
    memcpy(pk.data, rec + MN_PK, 64);
    memcpy(cache.data, rec + MN_CACHE, CACHE_SZ);
    memset(&secnonce, 0x55, sizeof(secnonce));
    memset(&pubnonce, 0x55, sizeof(pubnonce));
    ret = secp256k1_musig_nonce_gen(mctx, &secnonce, &pubnonce, secrand,
                                    (!g_cal_musig_drop_seckey && get64(rec + MN_FLAGS)) ? rec + MN_SK : NULL, &pk,
                                    get64(rec + MN_FLAGS + 8) ? rec + MN_MSG : NULL,
                                    get64(rec + MN_FLAGS + 16) ? &cache : NULL,
                                    get64(rec + MN_FLAGS + 24) ? rec + MN_EXTRA : NULL);
    put64(res, (uint64_t)(int64_t)ret);
    memcpy(res + 8, secnonce.data, 132);
    memcpy(res + 140, pubnonce.data, 132);
    memcpy(res + 272, secrand, 32);
}

static void gen_mkeyagg(unsigned char *rec) {
    uint64_t m = rnd();
    int n = (m % 16 == 15) ? 0 : 1 + (int)((m >> 4) % MAXN), i, same = (m >> 7) % 8 == 7;
    put64(rec, (uint64_t)n);
    put64(rec + 8, (uint64_t)((m >> 10) % 4 != 3));
    put64(rec + 16, (uint64_t)((m >> 12) % 4 != 3));
    memset(rec + 24, 0, MAXN * 64);
    for (i = 0; i < n; ++i) {
        unsigned char *d = rec + 24 + i * 64;
        if (i > 0 && (same || rnd() % 4 == 3)) memcpy(d, rec + 24 + (same ? 0 : (size_t)(rnd() % (uint64_t)i)) * 64, 64);
        else rnd_pubkey(d);
    }
}

static void run_mkeyagg(const unsigned char *rec, unsigned char *res) {
    int n = (int)get64(rec), i, ret;
    secp256k1_pubkey pks[MAXN];
    const secp256k1_pubkey *pp[MAXN];
    secp256k1_xonly_pubkey agg;
    secp256k1_musig_keyagg_cache cache;
    for (i = 0; i < n; ++i) {
        memcpy(pks[i].data, rec + 24 + i * 64, 64);
        pp[i] = &pks[i];
    }
    memset(&agg, 0, sizeof(agg));
    memset(&cache, 0, sizeof(cache));
    ret = secp256k1_musig_pubkey_agg(secp256k1_context_static, get64(rec + 8) ? &agg : NULL,
                                     get64(rec + 16) ? &cache : NULL, pp, (size_t)n);
    put64(res, (uint64_t)(int64_t)ret);
    memcpy(res + 8, agg.data, 64);
    memcpy(res + 72, cache.data, CACHE_SZ);
}

static const struct secp_sub mg_musig_subs[] = {{"mnonce", MNONCE_IN, MNONCE_OUT}, {"mkeyagg", MKEY_IN, MKEY_OUT}};

static void mg_musig_init(void) {
    mctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    gctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    g_cal_musig_drop_seckey = secp_cal_eq("musig_drop_seckey");
}

static int mg_musig_gen(int sub, unsigned char *rec) {
    if (sub == 0) gen_mnonce(rec);
    else gen_mkeyagg(rec);
    return 1;
}

static void mg_musig_run(int sub, const unsigned char *rec, unsigned char *out) {
    if (sub == 0) run_mnonce(rec, out);
    else run_mkeyagg(rec, out);
}

SECP_AREA_DEFINE(maggen_musig, mg_musig_subs, mg_musig_init, mg_musig_gen, mg_musig_run)
