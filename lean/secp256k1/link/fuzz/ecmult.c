#include "area.h"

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

typedef struct {
    rfe x, y, z;
    int64_t inf;
} rgej;

static void put_rfe(unsigned char *p, const rfe *a) {
    int i;
    for (i = 0; i < 5; ++i) put64(p + 8 * i, a->n[i]);
    put64(p + 40, (uint64_t)a->mag);
    put64(p + 48, (uint64_t)a->norm);
}

static void put_rgej(unsigned char *p, const rgej *a) {
    put_rfe(p, &a->x);
    put_rfe(p + 56, &a->y);
    put_rfe(p + 112, &a->z);
    put64(p + 168, (uint64_t)a->inf);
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

static void get_gej(secp256k1_gej *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + 56);
    get_fe(&r->z, p + 112);
    r->infinity = (int)(int64_t)get64(p + 168);
}

static void put_gej(unsigned char *p, const secp256k1_gej *a) {
    put_fe(p, &a->x);
    put_fe(p + 56, &a->y);
    put_fe(p + 112, &a->z);
    put64(p + 168, (uint64_t)(int64_t)a->infinity);
}

static void get_sc(secp256k1_scalar *r, const unsigned char *p) {
    int i;
    for (i = 0; i < 4; ++i) r->d[i] = get64(p + 8 * i);
}

static void put_sc(unsigned char *p, const secp256k1_scalar *a) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, a->d[i]);
}

static uint64_t rnd_bits(int b) {
    return b >= 64 ? rnd() : (rnd() & (((uint64_t)1 << b) - 1));
}

static void fe_rnd(secp256k1_fe *r) {
    unsigned char b[32];
    int i;
    do {
        for (i = 0; i < 32; ++i) b[i] = fin_u8(secp_f);
    } while (!secp256k1_fe_set_b32_limit(r, b));
}

static void fe_rnd_nz(secp256k1_fe *r) {
    fe_rnd(r);
    if (secp256k1_fe_normalizes_to_zero_var(r)) secp256k1_fe_set_int(r, 1);
}

static void fe_raw(rfe *o, const secp256k1_fe *a) {
    secp256k1_fe t = *a;
    int i;
    secp256k1_fe_normalize_var(&t);
    for (i = 0; i < 5; ++i) o->n[i] = t.n[i];
    o->mag = 1;
    o->norm = 1;
}

static void spread(rfe *o, const secp256k1_fe *a, int maxm) {
    int i, m, k;
    uint64_t sel;
    fe_raw(o, a);
    sel = fin_u8(secp_f) % 4;
    if (sel == 0) return;
    m = 1 + (int)(fin_u8(secp_f) % (uint64_t)maxm);
    if (sel == 1) m = maxm;
    k = (int)(fin_u8(secp_f) % (uint64_t)(2 * m));
    for (i = 0; i < 5; ++i) o->n[i] += (uint64_t)k * PL[i];
    if (m >= 2 && (fin_u8(secp_f) & 1)) {
        for (i = 1; i < 5; ++i) {
            if (o->n[i] >= 1 && o->n[i - 1] + ((uint64_t)1 << 52) <= 2 * (uint64_t)m * 0xFFFFFFFFFFFFFULL) {
                o->n[i] -= 1;
                o->n[i - 1] += (uint64_t)1 << 52;
                break;
            }
        }
    }
    o->mag = m;
    o->norm = 0;
}

static void any_rfe(rfe *a) {
    int i;
    uint64_t sel = fin_u8(secp_f) % 4;
    for (i = 0; i < 5; ++i) {
        switch (sel) {
        case 0: a->n[i] = rnd(); break;
        case 1: a->n[i] = rnd_bits(i == 4 ? 52 : 56); break;
        case 2: a->n[i] = (fin_u8(secp_f) & 1) ? UINT64_MAX : 0; break;
        default: a->n[i] = rnd_bits(i == 4 ? 49 : 53); break;
        }
    }
    a->mag = 0;
    a->norm = 0;
}

static void sc_rnd(secp256k1_scalar *s) {
    unsigned char b[32];
    int i, of;
    do {
        for (i = 0; i < 32; ++i) b[i] = fin_u8(secp_f);
        secp256k1_scalar_set_b32(s, b, &of);
    } while (of);
}

static void sc_small(secp256k1_scalar *s, int bits) {
    secp256k1_scalar_set_int(s, 0);
    s->d[0] = rnd_bits(bits < 64 ? bits : 64);
    if (bits > 64) s->d[1] = rnd_bits(bits - 64 < 64 ? bits - 64 : 64);
    if (bits > 128) s->d[2] = rnd_bits(bits - 128 < 64 ? bits - 128 : 64);
}

static const secp256k1_scalar sc_lambda = SECP256K1_SCALAR_CONST(
    0x5363AD4CUL, 0xC05C30E0UL, 0xA5261C02UL, 0x8812645AUL, 0x122E22EAUL, 0x20816678UL, 0xDF02967CUL, 0x1B23BD72UL);

static void sc_from_split(secp256k1_scalar *s, int sel1, int sel2) {
    secp256k1_scalar r1, r2;
    int k;
    for (k = 0; k < 2; ++k) {
        secp256k1_scalar *t = k ? &r2 : &r1;
        int sel = k ? sel2 : sel1;
        switch (sel) {
        case 0: secp256k1_scalar_set_int(t, 0); break;
        case 1: secp256k1_scalar_set_int(t, 1); break;
        case 2: sc_small(t, 127); break;
        case 3: sc_small(t, 128); break;
        case 4: secp256k1_scalar_set_int(t, 0); t->d[1] = 0x8000000000000000ULL; break;
        case 5: secp256k1_scalar_set_int(t, 0); t->d[1] = 0xA2A8918CA85BAFE2ULL; t->d[0] = fin_u8(secp_f) % 4; break;
        default: sc_small(t, 1 + (int)(fin_u8(secp_f) % 128)); break;
        }
        if (fin_u8(secp_f) & 1) secp256k1_scalar_negate(t, t);
    }
    secp256k1_scalar_mul(&r2, &r2, &sc_lambda);
    secp256k1_scalar_add(s, &r1, &r2);
}

static void sc_edge(secp256k1_scalar *s, int k) {
    secp256k1_scalar one;
    secp256k1_scalar_set_int(&one, 1);
    secp256k1_scalar_set_int(s, 0);
    switch (k % 24) {
    case 0: break;
    case 1: secp256k1_scalar_set_int(s, 1); break;
    case 2: secp256k1_scalar_set_int(s, 2); break;
    case 3: secp256k1_scalar_set_int(s, 3); break;
    case 4: secp256k1_scalar_negate(s, &one); break;
    case 5: secp256k1_scalar_set_int(s, 2); secp256k1_scalar_negate(s, s); break;
    case 6: s->d[0] = 0xDFE92F46681B20A0ULL; s->d[1] = 0x5D576E7357A4501DULL; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 7: s->d[0] = 0xDFE92F46681B20A1ULL; s->d[1] = 0x5D576E7357A4501DULL; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 8: s->d[0] = UINT64_MAX; s->d[1] = UINT64_MAX; break;
    case 9: s->d[2] = 1; break;
    case 10: s->d[2] = 1; s->d[0] = 1; break;
    case 11: s->d[2] = 2; break;
    case 12: *s = sc_lambda; break;
    case 13: secp256k1_scalar_negate(s, &sc_lambda); break;
    case 14: secp256k1_scalar_add(s, &sc_lambda, &one); break;
    case 15: s->d[3] = 0x8000000000000000ULL; break;
    case 16: s->d[0] = UINT64_MAX; s->d[1] = UINT64_MAX; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 17: secp256k1_scalar_set_int(s, 0x4000); break;
    case 18: secp256k1_scalar_set_int(s, 0x3FFF); break;
    case 19: s->d[1] = 1; break;
    case 20: sc_from_split(s, 0, 1); break;
    case 21: sc_from_split(s, 4, 0); break;
    case 22: sc_from_split(s, 5, 5); break;
    default: sc_from_split(s, 1, 4); break;
    }
}

static void sc_any(secp256k1_scalar *s) {
    uint64_t sel = fin_u8(secp_f) % 8;
    if (sel == 0) sc_edge(s, (int)(fin_u8(secp_f) % 24));
    else if (sel == 1) sc_small(s, 1 + (int)(fin_u8(secp_f) % 255));
    else if (sel == 2) sc_from_split(s, (int)(fin_u8(secp_f) % 7), (int)(fin_u8(secp_f) % 7));
    else sc_rnd(s);
}

static void point_mul(secp256k1_ge *r, const secp256k1_scalar *k) {
    secp256k1_gej t, inf;
    secp256k1_scalar zero;
    secp256k1_gej_set_infinity(&inf);
    secp256k1_scalar_set_int(&zero, 0);
    secp256k1_ecmult(&t, &inf, &zero, k);
    secp256k1_ge_set_gej_var(r, &t);
}

static void point_rnd(secp256k1_ge *r) {
    secp256k1_fe x, c, y;
    fe_rnd(&x);
    for (;;) {
        secp256k1_fe_sqr(&c, &x);
        secp256k1_fe_mul(&c, &c, &x);
        secp256k1_fe_add_int(&c, 7);
        if (secp256k1_fe_sqrt(&y, &c)) break;
        secp256k1_fe_add_int(&x, 1);
        secp256k1_fe_normalize_var(&x);
    }
    secp256k1_fe_normalize_var(&y);
    if (fin_u8(secp_f) & 1) {
        secp256k1_fe t = y;
        secp256k1_fe_negate(&y, &t, 1);
        secp256k1_fe_normalize_var(&y);
    }
    secp256k1_ge_set_xy(r, &x, &y);
}

static void point_edge(secp256k1_ge *r, int k) {
    secp256k1_scalar s;
    switch (k % 12) {
    case 0: *r = secp256k1_ge_const_g; return;
    case 1: secp256k1_ge_neg(r, &secp256k1_ge_const_g); return;
    case 2: secp256k1_scalar_set_int(&s, 2); break;
    case 3: secp256k1_scalar_set_int(&s, 3); break;
    case 4: secp256k1_scalar_set_int(&s, 7); break;
    case 5: secp256k1_scalar_set_int(&s, 15); break;
    case 6: secp256k1_scalar_set_int(&s, 17); break;
    case 7: s = sc_lambda; break;
    case 8: secp256k1_scalar_negate(&s, &sc_lambda); break;
    case 9: secp256k1_scalar_set_int(&s, 0); s.d[2] = 1; break;
    case 10: secp256k1_scalar_set_int(&s, 1 + (unsigned)(fin_u8(secp_f) % 40)); break;
    default: point_rnd(r); return;
    }
    point_mul(r, &s);
}

static void to_rgej(rgej *o, const secp256k1_ge *g) {
    secp256k1_fe Z, z2, z3, X, Y;
    if (fin_u8(secp_f) % 4 == 0) secp256k1_fe_set_int(&Z, 1);
    else fe_rnd_nz(&Z);
    secp256k1_fe_sqr(&z2, &Z);
    secp256k1_fe_mul(&z3, &z2, &Z);
    secp256k1_fe_mul(&X, &g->x, &z2);
    secp256k1_fe_mul(&Y, &g->y, &z3);
    spread(&o->x, &X, 4);
    spread(&o->y, &Y, 4);
    spread(&o->z, &Z, 1);
    o->inf = 0;
}

static void gen_point(rgej *o, int edge) {
    secp256k1_ge g;
    uint64_t sel = fin_u8(secp_f) % 16;
    if (edge >= 0) {
        if (edge == 12) {
            point_rnd(&g);
            to_rgej(o, &g);
            o->inf = 1;
            return;
        }
        point_edge(&g, edge);
        to_rgej(o, &g);
        return;
    }
    if (sel == 0) {
        point_rnd(&g);
        to_rgej(o, &g);
        o->inf = 1;
        return;
    }
    if (sel == 1) {
        any_rfe(&o->x);
        any_rfe(&o->y);
        any_rfe(&o->z);
        o->inf = (fin_u8(secp_f) & 1) ? (int64_t)(fin_u8(secp_f) % 5) - 2 : 0;
        return;
    }
    if (sel == 2) {
        secp256k1_fe x, y, z;
        fe_rnd(&x);
        fe_rnd(&y);
        fe_rnd(&z);
        spread(&o->x, &x, 4);
        spread(&o->y, &y, 4);
        spread(&o->z, &z, 1);
        o->inf = 0;
        return;
    }
    if (sel < 7) point_edge(&g, (int)(fin_u8(secp_f) % 12));
    else point_rnd(&g);
    to_rgej(o, &g);
}

static const struct secp_sub ecmult_subs[] = {{"rand", 240, 176}, {"edge", 240, 176}};

static void ecmult_init(void) {}

static int ecmult_gen(int sub, unsigned char *rec) {
    rgej a;
    secp256k1_scalar na, ng;
    if (sub == 1) {
        uint64_t k = fin_u8(secp_f);
        k = (k | (uint64_t)fin_u8(secp_f) << 8) % (13 * 24);
        gen_point(&a, (int)(k % 13));
        if (fin_u8(secp_f) & 1) {
            sc_edge(&na, (int)(k / 13));
            if (fin_u8(secp_f) & 1) sc_edge(&ng, (int)(fin_u8(secp_f) % 24)); else sc_any(&ng);
        } else {
            sc_edge(&ng, (int)(k / 13));
            if (fin_u8(secp_f) & 1) sc_edge(&na, (int)(fin_u8(secp_f) % 24)); else sc_any(&na);
        }
    } else {
        gen_point(&a, -1);
        sc_any(&na);
        sc_any(&ng);
    }
    put_rgej(rec, &a);
    put_sc(rec + 176, &na);
    put_sc(rec + 208, &ng);
    return 1;
}

static void ecmult_run(int sub, const unsigned char *rec, unsigned char *out) {
    secp256k1_gej a, r;
    secp256k1_scalar na, ng;
    (void)sub;
    get_gej(&a, rec);
    get_sc(&na, rec + 176);
    get_sc(&ng, rec + 208);
    secp256k1_ecmult(&r, &a, &na, &ng);
    put_gej(out, &r);
}

SECP_AREA_DEFINE(ecmult, ecmult_subs, ecmult_init, ecmult_gen, ecmult_run)
