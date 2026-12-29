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

static const uint64_t PL[5] = {0xFFFFEFFFFFC2FULL, 0xFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFULL, 0x0FFFFFFFFFFFFULL};

typedef struct {
    uint64_t n[5];
    int64_t mag, norm;
} rfe;

static void put_rfe(unsigned char *p, const rfe *a) {
    int i;
    for (i = 0; i < 5; ++i) put64(p + 8 * i, a->n[i]);
    put64(p + 40, (uint64_t)a->mag);
    put64(p + 48, (uint64_t)a->norm);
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

static void put_ge(unsigned char *p, const secp256k1_ge *a) {
    put_fe(p, &a->x);
    put_fe(p + FE_SZ, &a->y);
    put64(p + 2 * FE_SZ, (uint64_t)(int64_t)a->infinity);
}

static void put_gej(unsigned char *p, const secp256k1_gej *a) {
    put_fe(p, &a->x);
    put_fe(p + FE_SZ, &a->y);
    put_fe(p + 2 * FE_SZ, &a->z);
    put64(p + 3 * FE_SZ, (uint64_t)(int64_t)a->infinity);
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

static void put_ctx_gen(unsigned char *p, const secp256k1_ecmult_gen_context *c, int seeded) {
    put_sc(p, &c->scalar_offset);
    put_fe_full(p + SC_SZ, &c->ge_offset.x, 1, !seeded);
    put_fe_full(p + SC_SZ + FE_SZ, &c->ge_offset.y, seeded ? 1 : 2, 0);
    put64(p + SC_SZ + 2 * FE_SZ, (uint64_t)(int64_t)c->ge_offset.infinity);
    put_fe_full(p + SC_SZ + GE_SZ, &c->proj_blind, 1, !seeded);
    put64(p + SC_SZ + GE_SZ + FE_SZ, (uint64_t)(int64_t)c->built);
}

static void fe_rnd(secp256k1_fe *r) {
    unsigned char b[32];
    int i;
    do {
        for (i = 0; i < 32; ++i) b[i] = (unsigned char)rnd();
    } while (!secp256k1_fe_set_b32_limit(r, b));
}

static void spread(rfe *o, const secp256k1_fe *a, int maxm) {
    secp256k1_fe t = *a;
    int i, m, k;
    uint64_t sel;
    secp256k1_fe_normalize_var(&t);
    for (i = 0; i < 5; ++i) o->n[i] = t.n[i];
    o->mag = 1;
    o->norm = 1;
    sel = rnd() % 4;
    if (sel == 0) return;
    m = 1 + (int)(rnd() % (uint64_t)maxm);
    if (sel == 1) m = maxm;
    k = (int)(rnd() % (uint64_t)(2 * m));
    for (i = 0; i < 5; ++i) o->n[i] += (uint64_t)k * PL[i];
    o->mag = m;
    o->norm = 0;
}

static void sc_rnd(secp256k1_scalar *s) {
    unsigned char b[32];
    int i, of;
    do {
        for (i = 0; i < 32; ++i) b[i] = (unsigned char)rnd();
        secp256k1_scalar_set_b32(s, b, &of);
    } while (of);
}

static void sc_edge(secp256k1_scalar *s, int k) {
    secp256k1_scalar one;
    secp256k1_scalar_set_int(&one, 1);
    secp256k1_scalar_set_int(s, 0);
    switch (k % 12) {
    case 0: break;
    case 1: secp256k1_scalar_set_int(s, 1); break;
    case 2: secp256k1_scalar_negate(s, &one); break;
    case 3: secp256k1_scalar_set_int(s, 2); break;
    case 4: secp256k1_scalar_set_int(s, 2); secp256k1_scalar_negate(s, s); break;
    case 5: s->d[0] = 0xDFE92F46681B20A0ULL; s->d[1] = 0x5D576E7357A4501DULL; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 6: s->d[3] = 0x8000000000000000ULL; break;
    case 7: s->d[0] = UINT64_MAX; s->d[1] = UINT64_MAX; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 8: s->d[0] = 0x6044722cc7ae9e1eULL; s->d[1] = 0xe7f9b4a5f9130fa6ULL; s->d[2] = 1; s->d[3] = 0x8000000000000000ULL; break;
    case 9: s->d[0] = 0x6044722cc7ae9e1fULL; s->d[1] = 0xe7f9b4a5f9130fa6ULL; s->d[2] = 1; s->d[3] = 0x8000000000000000ULL; break;
    case 10: secp256k1_scalar_set_int(s, 1 + (unsigned)(rnd() % 64)); break;
    default: s->d[(rnd() % 4)] = (uint64_t)1 << (rnd() % 64); break;
    }
}

static void sc_any(secp256k1_scalar *s) {
    if (rnd() % 4 == 3) sc_edge(s, (int)(rnd() % 12));
    else sc_rnd(s);
}

static void point_rnd(secp256k1_ge *r) {
    secp256k1_fe x, c, y;
    int k;
    for (k = 0; k < 64; ++k) {
        fe_rnd(&x);
        secp256k1_fe_sqr(&c, &x);
        secp256k1_fe_mul(&c, &c, &x);
        secp256k1_fe_add_int(&c, 7);
        if (secp256k1_fe_sqrt(&y, &c)) break;
    }
    if (k == 64) {
        *r = secp256k1_ge_const_g;
        return;
    }
    secp256k1_fe_normalize_var(&y);
    if (rnd() & 1) {
        secp256k1_fe t = y;
        secp256k1_fe_negate(&y, &t, 1);
        secp256k1_fe_normalize_var(&y);
    }
    secp256k1_ge_set_xy(r, &x, &y);
}

static void point_mul(secp256k1_ge *r, const secp256k1_ge *p, const secp256k1_scalar *k) {
    secp256k1_gej t, pj;
    secp256k1_gej_set_ge(&pj, p);
    secp256k1_ecmult(&t, &pj, k, NULL);
    secp256k1_ge_set_gej_var(r, &t);
}

static void point_any(secp256k1_ge *r) {
    secp256k1_scalar s;
    switch (rnd() % 8) {
    case 0: *r = secp256k1_ge_const_g; return;
    case 1: secp256k1_ge_neg(r, &secp256k1_ge_const_g); return;
    case 2: secp256k1_scalar_set_int(&s, 2 + (unsigned)(rnd() % 30)); point_mul(r, &secp256k1_ge_const_g, &s); return;
    default: point_rnd(r); return;
    }
}

static void ge_rec(unsigned char *p, const secp256k1_ge *g, int infl) {
    rfe x, y;
    spread(&x, &g->x, 4);
    spread(&y, &g->y, 3);
    put_rfe(p, &x);
    put_rfe(p + FE_SZ, &y);
    put64(p + 2 * FE_SZ, (uint64_t)(int64_t)infl);
}

static void ctx_state(unsigned char *p, int verify) {
    secp256k1_context *c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    unsigned char seed[32];
    int k, i, seeded = 0, rounds = (int)(rnd() % 4);
    for (k = 0; k < rounds; ++k) {
        for (i = 0; i < 32; ++i) seed[i] = (unsigned char)rnd();
        if (rnd() % 8 == 7) memset(seed, 0, 32);
        seeded = rnd() % 10 != 9;
        secp256k1_context_randomize(c, seeded ? seed : NULL);
    }
    if (!verify && rnd() % 8 == 7) {
        secp256k1_ge g;
        rfe f;
        secp256k1_fe pb;
        point_any(&g);
        ge_rec(p + SC_SZ, &g, (int)(rnd() % 2));
        put_sc(p, &c->ecmult_gen_ctx.scalar_offset);
        fe_rnd(&pb);
        spread(&f, &pb, 2);
        put_rfe(p + SC_SZ + GE_SZ, &f);
        put64(p + SC_SZ + GE_SZ + FE_SZ, 1);
    } else {
        put_ctx_gen(p, &c->ecmult_gen_ctx, seeded);
    }
    secp256k1_context_destroy(c);
}

#define BLIND_IN (CTX_SZ + 8 + 32)
#define BLIND_OUT (8 + CTX_SZ)
#define GEJ_IN (CTX_SZ + SC_SZ)
#define GEJ_OUT (8 + GEJ_SZ + GE_SZ)

static void gen_blind(unsigned char *rec, int verify, int api) {
    int i, has = (rnd() % 5) != 4;
    ctx_state(rec, verify);
    if (api && rnd() % 16 == 15) put64(rec + SC_SZ + GE_SZ + FE_SZ, 0);
    put64(rec + CTX_SZ, (uint64_t)has);
    for (i = 0; i < 32; ++i) rec[CTX_SZ + 8 + i] = (unsigned char)rnd();
    if (rnd() % 16 == 15) memset(rec + CTX_SZ + 8, 0, 32);
}

static void run_randomize(const unsigned char *rec, unsigned char *res) {
    secp256k1_context *c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    int ret;
    get_ctx(&c->ecmult_gen_ctx, rec);
    ret = secp256k1_context_randomize(c, get64(rec + CTX_SZ) ? rec + CTX_SZ + 8 : NULL);
    put64(res, (uint64_t)(int64_t)ret);
    put_ctx(res + 8, &c->ecmult_gen_ctx);
    secp256k1_context_destroy(c);
}

static void run_blind(const unsigned char *rec, unsigned char *res) {
    secp256k1_ecmult_gen_context c;
    get_ctx(&c, rec);
    secp256k1_ecmult_gen_blind(&c, &secp256k1_context_static->hash_ctx, get64(rec + CTX_SZ) ? rec + CTX_SZ + 8 : NULL);
    put64(res, 0);
    put_ctx(res + 8, &c);
}

static void gen_gej(unsigned char *rec, int verify) {
    secp256k1_scalar s;
    ctx_state(rec, verify);
    if (rnd() % 8 == 7) sc_edge(&s, (int)(rnd() % 12));
    else sc_any(&s);
    put_sc(rec + CTX_SZ, &s);
}

static void run_gej(const unsigned char *rec, unsigned char *res) {
    secp256k1_ecmult_gen_context c;
    secp256k1_scalar s;
    secp256k1_gej r;
    secp256k1_ge g;
    get_ctx(&c, rec);
    get_sc(&s, rec + CTX_SZ);
    secp256k1_ecmult_gen_gej(&c, &r, &s);
    put64(res, 0);
    put_gej(res + 8, &r);
    secp256k1_ecmult_gen_ge(&c, &g, &s);
    put_ge(res + 8 + GEJ_SZ, &g);
}

static void gen_gtab(unsigned char *rec) {
    put64(rec, rnd() % COMB_BLOCKS);
    put64(rec + 8, rnd() % COMB_POINTS);
}

static void run_gtab(const unsigned char *rec, unsigned char *res) {
    const secp256k1_ge_storage *g = &secp256k1_ecmult_gen_prec_table[get64(rec)][get64(rec + 8)];
    int i;
    for (i = 0; i < 4; ++i) {
        put64(res + 8 * i, g->x.n[i]);
        put64(res + 32 + 8 * i, g->y.n[i]);
    }
}

static const struct secp_sub mg_gen_subs[] = {
    {"randomize", BLIND_IN, BLIND_OUT}, {"blind", BLIND_IN, BLIND_OUT}, {"gej", GEJ_IN, GEJ_OUT}, {"gtab", 16, 64}};

static void mg_gen_init(void) {}

static int mg_gen_gen(int sub, unsigned char *rec) {
    int verify = !(fin_u8(secp_f) & 1);
    if (sub <= 1) gen_blind(rec, verify, sub == 0);
    else if (sub == 2) gen_gej(rec, verify);
    else gen_gtab(rec);
    return 1;
}

static void mg_gen_run(int sub, const unsigned char *rec, unsigned char *out) {
    if (sub == 0) run_randomize(rec, out);
    else if (sub == 1) run_blind(rec, out);
    else if (sub == 2) run_gej(rec, out);
    else run_gtab(rec, out);
}

SECP_AREA_DEFINE(maggen_gen, mg_gen_subs, mg_gen_init, mg_gen_gen, mg_gen_run)
