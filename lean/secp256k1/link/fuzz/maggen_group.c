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

static void get_gej(secp256k1_gej *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + FE_SZ);
    get_fe(&r->z, p + 2 * FE_SZ);
    r->infinity = (int)(int64_t)get64(p + 3 * FE_SZ);
}

static void put_gej(unsigned char *p, const secp256k1_gej *a) {
    put_fe(p, &a->x);
    put_fe(p + FE_SZ, &a->y);
    put_fe(p + 2 * FE_SZ, &a->z);
    put64(p + 3 * FE_SZ, (uint64_t)(int64_t)a->infinity);
}

static uint64_t rnd_bits(int b) {
    return b >= 64 ? rnd() : (rnd() & (((uint64_t)1 << b) - 1));
}

static void fe_rnd(secp256k1_fe *r) {
    unsigned char b[32];
    int i;
    do {
        for (i = 0; i < 32; ++i) b[i] = (unsigned char)rnd();
    } while (!secp256k1_fe_set_b32_limit(r, b));
}

static void fe_rnd_nz(secp256k1_fe *r) {
    fe_rnd(r);
    if (secp256k1_fe_normalizes_to_zero_var(r)) secp256k1_fe_set_int(r, 1);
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

static void any_rfe(rfe *a) {
    int i;
    for (i = 0; i < 5; ++i) a->n[i] = (rnd() & 1) ? rnd() : rnd_bits(i == 4 ? 49 : 53);
    a->mag = 0;
    a->norm = 0;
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

static void ge_rec_norm(unsigned char *p, const secp256k1_ge *g, int infl) {
    secp256k1_fe x = g->x, y = g->y;
    secp256k1_fe_normalize_var(&x);
    secp256k1_fe_normalize_var(&y);
    put_fe_full(p, &x, 1, 1);
    put_fe_full(p + FE_SZ, &y, 1, 1);
    put64(p + 2 * FE_SZ, (uint64_t)(int64_t)infl);
}

static void gej_rec(unsigned char *p, const secp256k1_ge *g, int infl) {
    secp256k1_fe Z, z2, z3, X, Y;
    rfe x, y, z;
    if (rnd() % 4 == 3) secp256k1_fe_set_int(&Z, 1);
    else fe_rnd_nz(&Z);
    secp256k1_fe_sqr(&z2, &Z);
    secp256k1_fe_mul(&z3, &z2, &Z);
    secp256k1_fe_mul(&X, &g->x, &z2);
    secp256k1_fe_mul(&Y, &g->y, &z3);
    spread(&x, &X, 4);
    spread(&y, &Y, 4);
    spread(&z, &Z, 1);
    put_rfe(p, &x);
    put_rfe(p + FE_SZ, &y);
    put_rfe(p + 2 * FE_SZ, &z);
    put64(p + 3 * FE_SZ, (uint64_t)(int64_t)infl);
}

static void gej_rec_any(unsigned char *p, int verify, int allow_inf) {
    secp256k1_ge g;
    uint64_t sel = rnd() % 16;
    if (!verify && sel == 15) {
        rfe a;
        any_rfe(&a); put_rfe(p, &a);
        any_rfe(&a); put_rfe(p + FE_SZ, &a);
        any_rfe(&a); put_rfe(p + 2 * FE_SZ, &a);
        put64(p + 3 * FE_SZ, (rnd() & 1) ? (uint64_t)(rnd() % 3) : 0);
        return;
    }
    point_any(&g);
    gej_rec(p, &g, (allow_inf && sel == 14) ? 1 : 0);
}

#define ADDGE_IN (GEJ_SZ + GE_SZ)
#define ADDVAR_IN (2 * GEJ_SZ)
#define GOUT (8 + GEJ_SZ)
#define ALL_IN (16 + MAXN * GEJ_SZ)
#define ALL_OUT (8 + MAXN * GE_SZ)
#define MAGG_IN (8 + MAXN * 2 * GE_SZ)
#define MAGG_OUT (8 + 132)

static void gen_addge(unsigned char *rec, int verify) {
    secp256k1_ge a, b;
    uint64_t sel = rnd() % 8;
    point_any(&a);
    switch (sel) {
    case 0: b = a; break;
    case 1: secp256k1_ge_neg(&b, &a); break;
    case 2: { secp256k1_ge t; secp256k1_ge_mul_lambda(&t, &a); secp256k1_ge_neg(&b, &t); break; }
    case 3: { secp256k1_ge t, t2; secp256k1_ge_mul_lambda(&t, &a); secp256k1_ge_mul_lambda(&t2, &t); secp256k1_ge_neg(&b, &t2); break; }
    default: point_any(&b); break;
    }
    if (!verify && rnd() % 16 == 15) gej_rec_any(rec, 0, 1);
    else gej_rec(rec, &a, rnd() % 8 == 7);
    ge_rec(rec + GEJ_SZ, &b, (!verify && rnd() % 16 == 15) ? 1 : 0);
}

static void run_addge(const unsigned char *rec, unsigned char *res) {
    secp256k1_gej a, r;
    secp256k1_ge b;
    get_gej(&a, rec);
    get_ge(&b, rec + GEJ_SZ);
    secp256k1_gej_add_ge(&r, &a, &b);
    put64(res, 0);
    put_gej(res + 8, &r);
}

static void gen_addvar(unsigned char *rec, int verify) {
    secp256k1_ge a, b;
    uint64_t sel = rnd() % 6;
    point_any(&a);
    switch (sel) {
    case 0: b = a; break;
    case 1: secp256k1_ge_neg(&b, &a); break;
    default: point_any(&b); break;
    }
    if (!verify && rnd() % 16 == 15) gej_rec_any(rec, 0, 1);
    else gej_rec(rec, &a, rnd() % 8 == 7);
    gej_rec(rec + GEJ_SZ, &b, rnd() % 8 == 7);
}

static void run_addvar(const unsigned char *rec, unsigned char *res) {
    secp256k1_gej a, b, r;
    get_gej(&a, rec);
    get_gej(&b, rec + GEJ_SZ);
    secp256k1_gej_add_var(&r, &a, &b, NULL);
    put64(res, 0);
    put_gej(res + 8, &r);
}

static void gen_allgej(unsigned char *rec, int verify) {
    int var = (int)(rnd() & 1), n = (int)(rnd() % (MAXN + 1)), i;
    secp256k1_ge prev;
    point_any(&prev);
    put64(rec, (uint64_t)var);
    put64(rec + 8, (uint64_t)n);
    for (i = 0; i < n; ++i) {
        secp256k1_ge g;
        uint64_t sel = rnd() % 6;
        if (sel == 0) g = prev;
        else if (sel == 1) secp256k1_ge_neg(&g, &prev);
        else point_any(&g);
        if (!verify && rnd() % 16 == 15) gej_rec_any(rec + 16 + i * GEJ_SZ, 0, 1);
        else gej_rec(rec + 16 + i * GEJ_SZ, &g, (var || !verify) && rnd() % 5 == 4);
        prev = g;
    }
}

static void run_allgej(const unsigned char *rec, unsigned char *res) {
    int var = (int)get64(rec), n = (int)get64(rec + 8), i;
    secp256k1_gej a[MAXN];
    secp256k1_ge r[MAXN];
    for (i = 0; i < n; ++i) get_gej(&a[i], rec + 16 + i * GEJ_SZ);
    memset(r, 0, sizeof(r));
    if (var) secp256k1_ge_set_all_gej_var(r, a, (size_t)n);
    else secp256k1_ge_set_all_gej(r, a, (size_t)n);
    for (i = 0; i < n; ++i) put_ge(res + 8 + i * GE_SZ, &r[i]);
}

static void magg_ge(unsigned char *p, const secp256k1_ge *g, int verify) {
    uint64_t sel = rnd() % 32;
    if (!verify && sel == 31) {
        rfe a;
        any_rfe(&a); put_rfe(p, &a);
        any_rfe(&a); put_rfe(p + FE_SZ, &a);
        put64(p + 2 * FE_SZ, (rnd() & 1) ? (uint64_t)(rnd() % 3) : 0);
        return;
    }
    if (sel == 30) ge_rec(p, g, 1);
    else if (sel < 15) ge_rec(p, g, 0);
    else ge_rec_norm(p, g, 0);
}

static void gen_magg(unsigned char *rec, int verify) {
    int n = (rnd() % 16 == 15) ? 0 : 1 + (int)(rnd() % MAXN), i, j;
    secp256k1_ge prev[2];
    point_any(&prev[0]);
    point_any(&prev[1]);
    put64(rec, (uint64_t)n);
    for (i = 0; i < n; ++i) {
        for (j = 0; j < 2; ++j) {
            secp256k1_ge g;
            uint64_t sel = rnd() % 6;
            if (sel == 0) g = prev[j];
            else if (sel == 1) secp256k1_ge_neg(&g, &prev[j]);
            else point_any(&g);
            magg_ge(rec + 8 + (2 * i + j) * GE_SZ, &g, verify);
            prev[j] = g;
        }
    }
}

static void run_magg(const unsigned char *rec, unsigned char *res) {
    int n = (int)get64(rec), i, j, ret;
    secp256k1_musig_pubnonce pn[MAXN];
    const secp256k1_musig_pubnonce *pp[MAXN];
    secp256k1_musig_aggnonce agg;
    for (i = 0; i < n; ++i) {
        secp256k1_ge g[2];
        for (j = 0; j < 2; ++j) get_ge(&g[j], rec + 8 + (2 * i + j) * GE_SZ);
        secp256k1_musig_pubnonce_save(&pn[i], g);
        pp[i] = &pn[i];
    }
    memset(&agg, 0, sizeof(agg));
    ret = secp256k1_musig_nonce_agg(secp256k1_context_static, &agg, pp, (size_t)n);
    put64(res, (uint64_t)(int64_t)ret);
    memcpy(res + 8, agg.data, sizeof(agg.data));
}

static const struct secp_sub mg_group_subs[] = {
    {"addge", ADDGE_IN, GOUT}, {"addvar", ADDVAR_IN, GOUT}, {"allgej", ALL_IN, ALL_OUT}, {"magg", MAGG_IN, MAGG_OUT}};

static void mg_group_init(void) {}

static int mg_group_gen(int sub, unsigned char *rec) {
    int verify = !(fin_u8(secp_f) & 1);
    switch (sub) {
    case 0: gen_addge(rec, verify); break;
    case 1: gen_addvar(rec, verify); break;
    case 2: gen_allgej(rec, verify); break;
    default: gen_magg(rec, verify); break;
    }
    return 1;
}

static void mg_group_run(int sub, const unsigned char *rec, unsigned char *out) {
    switch (sub) {
    case 0: run_addge(rec, out); break;
    case 1: run_addvar(rec, out); break;
    case 2: run_allgej(rec, out); break;
    default: run_magg(rec, out); break;
    }
}

SECP_AREA_DEFINE(maggen_group, mg_group_subs, mg_group_init, mg_group_gen, mg_group_run)
