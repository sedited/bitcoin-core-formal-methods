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

static void get_ge(secp256k1_ge *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + FE_SZ);
    r->infinity = (int)(int64_t)get64(p + 2 * FE_SZ);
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

#define MULTI_IN (48 + MAXN * (SC_SZ + GE_SZ))
#define GOUT (8 + GEJ_SZ)

typedef struct {
    secp256k1_scalar sc[MAXN];
    secp256k1_ge pt[MAXN];
} mdata;

static int mcb(secp256k1_scalar *sc, secp256k1_ge *pt, size_t idx, void *data) {
    mdata *d = (mdata *)data;
    *sc = d->sc[idx];
    *pt = d->pt[idx];
    return 1;
}

static void gen_multi(unsigned char *rec) {
    int n = (int)(rnd() % (MAXN + 1)), i;
    secp256k1_scalar g;
    secp256k1_ge prev;
    point_any(&prev);
    put64(rec, rnd() & 1);
    sc_any(&g);
    put_sc(rec + 8, &g);
    put64(rec + 40, (uint64_t)n);
    for (i = 0; i < n; ++i) {
        secp256k1_scalar s;
        secp256k1_ge p;
        uint64_t sel = rnd() % 6;
        sc_any(&s);
        if (sel == 0) p = prev;
        else if (sel == 1) secp256k1_ge_neg(&p, &prev);
        else point_any(&p);
        put_sc(rec + 48 + i * (SC_SZ + GE_SZ), &s);
        ge_rec(rec + 48 + i * (SC_SZ + GE_SZ) + SC_SZ, &p, rnd() % 8 == 7);
        prev = p;
    }
}

static int load_multi(const unsigned char *rec, mdata *d, secp256k1_scalar *g) {
    int n = (int)get64(rec + 40), i;
    get_sc(g, rec + 8);
    for (i = 0; i < n; ++i) {
        get_sc(&d->sc[i], rec + 48 + i * (SC_SZ + GE_SZ));
        get_ge(&d->pt[i], rec + 48 + i * (SC_SZ + GE_SZ) + SC_SZ);
    }
    return n;
}

static void run_multi(const unsigned char *rec, unsigned char *res) {
    mdata d;
    secp256k1_scalar g;
    secp256k1_gej r;
    int n = load_multi(rec, &d, &g);
    if (!secp256k1_ecmult_multi_var(&secp256k1_context_static->error_callback, NULL, &r, get64(rec) ? &g : NULL, mcb, &d, (size_t)n)) {
        put64(res, 1);
        return;
    }
    put64(res, 0);
    put_gej(res + 8, &r);
}

static secp256k1_scratch *scr;

static void run_strauss(const unsigned char *rec, unsigned char *res) {
    mdata d;
    secp256k1_scalar g;
    secp256k1_gej r;
    int n = load_multi(rec, &d, &g);
    scr->alloc_size = 0;
    if (!secp256k1_ecmult_strauss_batch(&secp256k1_context_static->error_callback, scr, &r, get64(rec) ? &g : NULL, mcb, &d, (size_t)n, 0)) {
        put64(res, 1);
        return;
    }
    put64(res, 0);
    put_gej(res + 8, &r);
}

static const struct secp_sub mg_multi_subs[] = {{"multi", MULTI_IN, GOUT}, {"strauss", MULTI_IN, GOUT}};

static void mg_multi_init(void) { scr = secp256k1_scratch_create(&secp256k1_context_static->error_callback, 1 << 20); }

static int mg_multi_gen(int sub, unsigned char *rec) {
    (void)sub;
    gen_multi(rec);
    return 1;
}

static void mg_multi_run(int sub, const unsigned char *rec, unsigned char *out) {
    if (sub == 0) run_multi(rec, out);
    else run_strauss(rec, out);
}

SECP_AREA_DEFINE(maggen_multi, mg_multi_subs, mg_multi_init, mg_multi_gen, mg_multi_run)
