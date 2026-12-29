#include "area.h"

static secp256k1_context *sctx;
static uint64_t mix_ctr;

static uint64_t mix(void) {
    uint64_t z = (mix_ctr += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint64_t mrnd(void) { return rnd() ^ mix(); }

static unsigned char rnd8(void) { return (unsigned char)(fin_u8(secp_f) ^ mix()); }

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
    for (i = 0; i < n; ++i) p[i] = rnd8();
}

static uint64_t rnd_bits(int b) {
    return b >= 64 ? mrnd() : (mrnd() & (((uint64_t)1 << b) - 1));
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
    get_fe(&r->y, p + 56);
    r->infinity = (int)(int64_t)get64(p + 112);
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

static void fe_rnd(secp256k1_fe *r) {
    unsigned char b[32];
    do fillr(b, 32); while (!secp256k1_fe_set_b32_limit(r, b));
}

static void fe_rnd_nz(secp256k1_fe *r) {
    do fe_rnd(r); while (secp256k1_fe_normalizes_to_zero_var(r));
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
    sel = mrnd() % 4;
    if (sel == 0) return;
    m = 1 + (int)(mrnd() % (uint64_t)maxm);
    if (sel == 1) m = maxm;
    k = (int)(mrnd() % (uint64_t)(2 * m));
    for (i = 0; i < 5; ++i) o->n[i] += (uint64_t)k * PL[i];
    if (m >= 2 && (mrnd() & 1)) {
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
    uint64_t sel = mrnd() % 4;
    for (i = 0; i < 5; ++i) {
        switch (sel) {
        case 0: a->n[i] = mrnd(); break;
        case 1: a->n[i] = rnd_bits(i == 4 ? 52 : 56); break;
        case 2: a->n[i] = (mrnd() & 1) ? UINT64_MAX : 0; break;
        default: a->n[i] = rnd_bits(i == 4 ? 49 : 53); break;
        }
    }
    a->mag = (int64_t)(mrnd() % 40) - 4;
    a->norm = (int64_t)(mrnd() % 3);
}

static void sc_rnd(secp256k1_scalar *s) {
    unsigned char b[32];
    int of;
    do {
        fillr(b, 32);
        secp256k1_scalar_set_b32(s, b, &of);
    } while (of);
}

static void sc_small(secp256k1_scalar *s, int bits) {
    secp256k1_scalar_set_int(s, 0);
    s->d[0] = rnd_bits(bits < 64 ? bits : 64);
    if (bits > 64) s->d[1] = rnd_bits(bits - 64 < 64 ? bits - 64 : 64);
    if (bits > 128) s->d[2] = rnd_bits(bits - 128 < 64 ? bits - 128 : 64);
}

static void sc_edge(secp256k1_scalar *s, int k) {
    secp256k1_scalar one;
    secp256k1_scalar_set_int(&one, 1);
    secp256k1_scalar_set_int(s, 0);
    switch (k % 16) {
    case 0: break;
    case 1: secp256k1_scalar_set_int(s, 1); break;
    case 2: secp256k1_scalar_set_int(s, 2); break;
    case 3: secp256k1_scalar_negate(s, &one); break;
    case 4: secp256k1_scalar_set_int(s, 2); secp256k1_scalar_negate(s, s); break;
    case 5: s->d[0] = 0xDFE92F46681B20A0ULL; s->d[1] = 0x5D576E7357A4501DULL; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 6: s->d[0] = 0xDFE92F46681B20A1ULL; s->d[1] = 0x5D576E7357A4501DULL; s->d[2] = UINT64_MAX; s->d[3] = 0x7FFFFFFFFFFFFFFFULL; break;
    case 7: s->d[2] = 1; break;
    case 8: s->d[0] = UINT64_MAX; s->d[1] = UINT64_MAX; break;
    case 9: s->d[3] = 0x8000000000000000ULL; break;
    case 10: s->d[0] = 0xb5c2c1dcde9798d9ULL; s->d[1] = 0x589ae84826ba29e4ULL; s->d[2] = 0xc2bdd6bf7c118d6bULL; s->d[3] = 0xa4e88a7dcb13034eULL; secp256k1_scalar_negate(s, s); break;
    case 11: s->d[0] = 0xb5c2c1dcde9798d9ULL; s->d[1] = 0x589ae84826ba29e4ULL; s->d[2] = 0xc2bdd6bf7c118d6bULL; s->d[3] = 0xa4e88a7dcb13034eULL; break;
    case 12: sc_small(s, 1 + (int)(mrnd() % 255)); break;
    case 13: secp256k1_scalar_set_int(s, 3); break;
    case 14: sc_small(s, 129); secp256k1_scalar_negate(s, s); break;
    default: sc_rnd(s); break;
    }
}

static void point_rnd(secp256k1_ge *r) {
    secp256k1_fe x, c, y;
    for (;;) {
        fe_rnd(&x);
        secp256k1_fe_sqr(&c, &x);
        secp256k1_fe_mul(&c, &c, &x);
        secp256k1_fe_add_int(&c, 7);
        if (secp256k1_fe_sqrt(&y, &c)) break;
    }
    secp256k1_fe_normalize_var(&y);
    if (mrnd() & 1) {
        secp256k1_fe t = y;
        secp256k1_fe_negate(&y, &t, 1);
        secp256k1_fe_normalize_var(&y);
    }
    secp256k1_ge_set_xy(r, &x, &y);
}

static void point_small(secp256k1_ge *r, unsigned k) {
    secp256k1_gej t;
    secp256k1_scalar s;
    secp256k1_scalar_set_int(&s, k);
    secp256k1_ecmult_gen_gej(&sctx->ecmult_gen_ctx, &t, &s);
    secp256k1_ge_set_gej_var(r, &t);
}

static void ge_rec(unsigned char *p, const secp256k1_ge *g, int inf, int any) {
    rfe x, y;
    if (any) {
        any_rfe(&x);
        any_rfe(&y);
    } else {
        spread(&x, &g->x, 4);
        spread(&y, &g->y, 3);
    }
    put_rfe(p, &x);
    put_rfe(p + 56, &y);
    put64(p + 112, (uint64_t)(int64_t)inf);
}

static void gej_rec(unsigned char *p, const secp256k1_ge *g, int inf) {
    secp256k1_fe Z, z2, z3, X, Y;
    rfe x, y, z;
    if (mrnd() % 4 == 0) secp256k1_fe_set_int(&Z, 1);
    else fe_rnd_nz(&Z);
    secp256k1_fe_sqr(&z2, &Z);
    secp256k1_fe_mul(&z3, &z2, &Z);
    secp256k1_fe_mul(&X, &g->x, &z2);
    secp256k1_fe_mul(&Y, &g->y, &z3);
    spread(&x, &X, 4);
    spread(&y, &Y, 4);
    spread(&z, &Z, 1);
    put_rfe(p, &x);
    put_rfe(p + 56, &y);
    put_rfe(p + 112, &z);
    put64(p + 168, (uint64_t)(int64_t)inf);
}

static void fe_edge(secp256k1_fe *r, int k) {
    unsigned char b[32];
    memset(b, 0, 32);
    switch (k % 10) {
    case 0: break;
    case 1: b[31] = 1; break;
    case 2: memset(b, 0xff, 32); break;
    case 3: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x2f; break;
    case 4: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x2e; break;
    case 5: b[31] = 7; break;
    case 6: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x28; break;
    default: fillr(b, 32); break;
    }
    secp256k1_fe_set_b32_mod(r, b);
}

static void fe_bytes_edge(unsigned char *b, int k) {
    secp256k1_fe f;
    memset(b, 0, 32);
    switch (k % 12) {
    case 0: break;
    case 1: b[31] = 1; break;
    case 2: memset(b, 0xff, 32); break;
    case 3: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x2f; break;
    case 4: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x30; break;
    case 5: memset(b, 0xff, 32); b[27] = 0xfe; b[30] = 0xfc; b[31] = 0x2e; break;
    case 6: fe_rnd(&f); secp256k1_fe_get_b32(b, &f); break;
    default: fillr(b, 32); break;
    }
}

static void ell_rec(unsigned char *e, int k) {
    secp256k1_fe u, t, c;
    int ku = k % 12, kt = (k / 12) % 14;
    fe_bytes_edge(e, ku);
    if (kt < 12) {
        fe_bytes_edge(e + 32, kt);
        return;
    }
    secp256k1_fe_set_b32_mod(&u, e);
    if (secp256k1_fe_normalizes_to_zero_var(&u)) secp256k1_fe_set_int(&u, 1);
    secp256k1_fe_sqr(&c, &u);
    secp256k1_fe_mul(&c, &c, &u);
    secp256k1_fe_add_int(&c, 7);
    secp256k1_fe_negate(&c, &c, 2);
    for (;;) {
        if (secp256k1_fe_sqrt(&t, &c)) break;
        fe_rnd_nz(&u);
        secp256k1_fe_normalize_var(&u);
        secp256k1_fe_get_b32(e, &u);
        secp256k1_fe_sqr(&c, &u);
        secp256k1_fe_mul(&c, &c, &u);
        secp256k1_fe_add_int(&c, 7);
        secp256k1_fe_negate(&c, &c, 2);
    }
    secp256k1_fe_normalize_var(&t);
    if (kt == 13) {
        secp256k1_fe t2 = t;
        secp256k1_fe_negate(&t, &t2, 1);
        secp256k1_fe_normalize_var(&t);
    }
    secp256k1_fe_get_b32(e + 32, &t);
}

static const secp256k1_fe c_beta = SECP256K1_FE_CONST(0x7ae96a2bul, 0x657c0710ul, 0x6e64479eul, 0xac3434e9ul,
    0x9cf04975ul, 0x12f58995ul, 0xc1396c28ul, 0x719501eeul);

static void gen_addge(unsigned char *r, uint64_t i, int verify) {
    secp256k1_ge a, b;
    int k = (int)(i % 10);
    point_rnd(&a);
    point_rnd(&b);
    if (k == 1) b = a;
    if (k == 2) secp256k1_ge_neg(&b, &a);
    if (k == 3) {
        secp256k1_fe_mul(&b.x, &a.x, &c_beta);
        secp256k1_fe_normalize_var(&b.x);
        secp256k1_fe_negate(&b.y, &a.y, 1);
        secp256k1_fe_normalize_var(&b.y);
    }
    if (k == 4) {
        secp256k1_fe_mul(&b.x, &a.x, &c_beta);
        secp256k1_fe_mul(&b.x, &b.x, &c_beta);
        secp256k1_fe_normalize_var(&b.x);
        secp256k1_fe_negate(&b.y, &a.y, 1);
        secp256k1_fe_normalize_var(&b.y);
    }
    if (k == 5) {
        secp256k1_fe_mul(&b.x, &a.x, &c_beta);
        secp256k1_fe_normalize_var(&b.x);
        b.y = a.y;
    }
    gej_rec(r, &a, k == 6 ? 1 : 0);
    if (!verify && k == 7) {
        rfe x, y, z;
        any_rfe(&x);
        any_rfe(&y);
        any_rfe(&z);
        put_rfe(r, &x);
        put_rfe(r + 56, &y);
        put_rfe(r + 112, &z);
    }
    ge_rec(r + 176, &b, (!verify && k == 8) ? 1 : 0, !verify && k == 9);
}

static void gen_cgej(unsigned char *r, uint64_t i, int verify) {
    secp256k1_ge a;
    secp256k1_scalar q;
    int k = (int)(i % 8);
    if (k == 0) a = secp256k1_ge_const_g;
    else if (k == 1) point_small(&a, 1 + (unsigned)(mrnd() % 40));
    else point_rnd(&a);
    if (!verify && k == 7) {
        secp256k1_fe x, y;
        fe_rnd(&x);
        fe_rnd(&y);
        secp256k1_ge_set_xy(&a, &x, &y);
    }
    ge_rec(r, &a, k == 6 ? 1 : 0, 0);
    sc_edge(&q, (int)((i / 8) % 16));
    put_sc(r + 120, &q);
}

static void gen_xonly(unsigned char *r, uint64_t i, int verify) {
    secp256k1_fe n, d;
    secp256k1_ge p;
    secp256k1_scalar q;
    rfe rn, rd;
    int k = (int)(i % 8), known = (int)((i / 8) % 2), dnull = (int)((i / 16) % 2);
    point_rnd(&p);
    fe_rnd_nz(&d);
    if (k < 5) {
        secp256k1_fe_mul(&n, &p.x, &d);
    } else if (k == 5) {
        fe_edge(&n, (int)(mrnd() % 10));
    } else {
        fe_rnd(&n);
    }
    if (dnull) secp256k1_fe_set_int(&d, 1);
    if (dnull) n = p.x;
    if (!verify && k == 7) fe_edge(&d, (int)(mrnd() % 3));
    spread(&rn, &n, k == 4 ? 8 : 3);
    spread(&rd, &d, k == 4 ? 8 : 6);
    put_rfe(r, &rn);
    put_rfe(r + 56, &rd);
    put64(r + 112, (uint64_t)dnull);
    sc_edge(&q, (int)((i / 32) % 16));
    if (verify && secp256k1_scalar_is_zero(&q)) secp256k1_scalar_set_int(&q, 1);
    put_sc(r + 120, &q);
    put64(r + 152, (uint64_t)known);
}

static void gen_frac(unsigned char *r, uint64_t i, int verify) {
    unsigned char e[64];
    secp256k1_fe u, t;
    rfe ru, rt;
    (void)verify;
    ell_rec(e, (int)(i % 168));
    secp256k1_fe_set_b32_mod(&u, e);
    secp256k1_fe_set_b32_mod(&t, e + 32);
    fe_raw(&ru, &u);
    fe_raw(&rt, &t);
    ru.n[0] = u.n[0]; ru.n[1] = u.n[1]; ru.n[2] = u.n[2]; ru.n[3] = u.n[3]; ru.n[4] = u.n[4]; ru.norm = 0;
    rt.n[0] = t.n[0]; rt.n[1] = t.n[1]; rt.n[2] = t.n[2]; rt.n[3] = t.n[3]; rt.n[4] = t.n[4]; rt.norm = 0;
    put_rfe(r, &ru);
    put_rfe(r + 56, &rt);
}

static void gen_decode(unsigned char *r, uint64_t i, int verify) {
    (void)verify;
    ell_rec(r, (int)(i % 168));
}

static void gen_xdh(unsigned char *r, uint64_t i, int verify) {
    (void)verify;
    ell_rec(r, (int)(i % 168));
    ell_rec(r + 64, (int)(mrnd() % 168));
    if (mrnd() & 1) {
        unsigned char t[64];
        memcpy(t, r, 64);
        memcpy(r, r + 64, 64);
        memcpy(r + 64, t, 64);
    }
    switch ((i / 168) % 6) {
    case 0: memset(r + 128, 0, 32); break;
    case 1: fe_bytes_edge(r + 128, (int)(mrnd() % 12)); break;
    case 2: memset(r + 128, 0xff, 32); break;
    default: fillr(r + 128, 32); break;
    }
    put64(r + 160, (uint64_t)((i / 7) % 2));
}

static void gen_recover(unsigned char *r, uint64_t i, int verify) {
    secp256k1_ecdsa_recoverable_signature sig;
    secp256k1_scalar sr, ss;
    unsigned char key[32], msg[32];
    int k = (int)(i % 12);
    (void)verify;
    fillr(msg, 32);
    do fillr(key, 32); while (!secp256k1_ec_seckey_verify(sctx, key));
    if (k == 0 && secp256k1_ecdsa_sign_recoverable(sctx, &sig, msg, key, NULL, NULL)) {
        memcpy(r, sig.data, 65);
    } else {
        sc_edge(&sr, (int)(mrnd() % 16));
        sc_edge(&ss, (int)(mrnd() % 16));
        if (k == 1) {
            secp256k1_scalar_set_int(&sr, 0);
            sr.d[0] = rnd_bits(60);
            sr.d[1] = rnd_bits(1) ? 0x45512319ULL : 0x4551231950B75FC4ULL;
            sr.d[2] = 1;
        }
        if (k == 2) {
            secp256k1_scalar_set_int(&sr, 0);
            sr.d[0] = 0x402DA1722FC9BAEEULL + (mrnd() % 3) - 1;
            sr.d[1] = 0x4551231950B75FC4ULL;
            sr.d[2] = 1;
        }
        if (k == 3) sc_rnd(&sr);
        if (k == 4) sc_rnd(&ss);
        put_sc(r, &sr);
        put_sc(r + 32, &ss);
        r[64] = (unsigned char)(mrnd() % 4);
    }
    memcpy(r + 65, msg, 32);
    if (k == 5) r[64] = (unsigned char)(mrnd() % 4);
}

static void gen_parsec(unsigned char *r, uint64_t i, int verify) {
    int k = (int)(i % 6);
    (void)verify;
    fe_bytes_edge(r, (int)(mrnd() % 12));
    fe_bytes_edge(r + 32, (int)(mrnd() % 12));
    if (k == 0) {
        memcpy(r, "\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xfe\xba\xae\xdc\xe6\xaf\x48\xa0\x3b\xbf\xd2\x5e\x8c\xd0\x36\x41\x41", 32);
    }
    if (k == 1) fillr(r, 64);
    put64(r + 64, (uint64_t)(int64_t)(k == 2 ? (int)(mrnd() % 7) - 2 : (int)(mrnd() % 4)));
}

static void gen_inv(unsigned char *r, uint64_t i, int verify) {
    secp256k1_ge p;
    secp256k1_fe u, x;
    rfe rx, ru;
    int k = (int)(i % 8);
    point_rnd(&p);
    x = p.x;
    fe_rnd(&u);
    if (k == 1) secp256k1_fe_set_int(&u, 0);
    if (k == 2) u = x;
    if (k == 3) {
        secp256k1_ge q;
        secp256k1_fe t;
        point_rnd(&q);
        secp256k1_fe_add(&q.x, &x);
        secp256k1_fe_negate(&t, &q.x, 5);
        secp256k1_fe_normalize_var(&t);
        u = t;
    }
    if (!verify && k == 7) fe_rnd(&x);
    spread(&rx, &x, 4);
    spread(&ru, &u, 4);
    put_rfe(r, &rx);
    put_rfe(r + 56, &ru);
    put64(r + 112, (uint64_t)(int64_t)((!verify && (i % 13) == 12) ? 8 : (int)((i / 8) % 8)));
}

static void gen_scal(unsigned char *r, uint64_t i, int cm, int verify) {
    secp256k1_scalar a, b;
    sc_edge(&a, (int)(i % 16));
    if (!verify && (i % 5) == 4) {
        a.d[0] = mrnd(); a.d[1] = mrnd(); a.d[2] = mrnd(); a.d[3] = mrnd();
    }
    put_sc(r, &a);
    if (cm) {
        sc_edge(&b, (int)(mrnd() % 16));
        put_sc(r + 32, &b);
        put64(r + 64, (uint64_t)(int64_t)((i % 7) == 6 ? 2 : (int)(mrnd() % 2)));
    }
}

static int copy_x(unsigned char *output, const unsigned char *x32, const unsigned char *a, const unsigned char *b, void *data) {
    (void)a;
    (void)b;
    (void)data;
    memcpy(output, x32, 32);
    return 1;
}

enum { M_HALF, M_CMOV, M_ADDGE, M_CGEJ, M_XONLY, M_FRAC, M_DECODE, M_XDH, M_RECOVER, M_PARSEC, M_INV };

static const struct secp_sub magconst_subs[] = {
    {"half", 32, 32}, {"cmov", 72, 32}, {"addge", 296, 176}, {"cgej", 152, 176},
    {"xonly", 160, 64}, {"frac", 112, 112}, {"decode", 64, 64}, {"xdh", 168, 40},
    {"recover", 104, 72}, {"parsec", 72, 73}, {"inv", 120, 64},
    {"half_pre", 32, 32}, {"cmov_pre", 72, 32}, {"addge_pre", 296, 176}, {"cgej_pre", 152, 176},
    {"xonly_pre", 160, 64}, {"inv_pre", 120, 64}};

static const int magconst_op[] = {
    M_HALF, M_CMOV, M_ADDGE, M_CGEJ, M_XONLY, M_FRAC, M_DECODE, M_XDH, M_RECOVER, M_PARSEC, M_INV,
    M_HALF, M_CMOV, M_ADDGE, M_CGEJ, M_XONLY, M_INV};

#define MAGCONST_NOPS 11

static void magconst_init(void) { sctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE); }

static int magconst_gen(int sub, unsigned char *r) {
    int m = magconst_op[sub], verify = sub >= MAGCONST_NOPS;
    uint64_t i;
    size_t j;
    mix_ctr = 0xCBF29CE484222325ULL ^ (uint64_t)sub;
    for (j = secp_f->o; j < secp_f->n; ++j) mix_ctr = (mix_ctr ^ secp_f->p[j]) * 0x100000001B3ULL;
    i = mrnd();
    switch (m) {
    case M_HALF: gen_scal(r, i, 0, verify); break;
    case M_CMOV: gen_scal(r, i, 1, verify); break;
    case M_ADDGE: gen_addge(r, i, verify); break;
    case M_CGEJ: gen_cgej(r, i, verify); break;
    case M_XONLY: gen_xonly(r, i, verify); break;
    case M_FRAC: gen_frac(r, i, verify); break;
    case M_DECODE: gen_decode(r, i, verify); break;
    case M_XDH: gen_xdh(r, i, verify); break;
    case M_RECOVER: gen_recover(r, i, verify); break;
    case M_PARSEC: gen_parsec(r, i, verify); break;
    default: gen_inv(r, i, verify); break;
    }
    return 1;
}

static void magconst_run(int sub, const unsigned char *r, unsigned char *o) {
    switch (magconst_op[sub]) {
    case M_ADDGE: {
        secp256k1_gej a, res;
        secp256k1_ge b;
        get_gej(&a, r);
        get_ge(&b, r + 176);
        secp256k1_gej_add_ge(&res, &a, &b);
        put_gej(o, &res);
        break;
    }
    case M_HALF: {
        secp256k1_scalar a, b;
        get_sc(&a, r);
        secp256k1_scalar_half(&b, &a);
        put_sc(o, &b);
        break;
    }
    case M_CMOV: {
        secp256k1_scalar a, b;
        get_sc(&a, r);
        get_sc(&b, r + 32);
        secp256k1_scalar_cmov(&a, &b, (int)(int64_t)get64(r + 64));
        put_sc(o, &a);
        break;
    }
    case M_CGEJ: {
        secp256k1_ge a;
        secp256k1_gej res;
        secp256k1_scalar q;
        get_ge(&a, r);
        get_sc(&q, r + 120);
        secp256k1_ecmult_const_gej(&res, &a, &q);
        put_gej(o, &res);
        break;
    }
    case M_XONLY: {
        secp256k1_fe n, d, res;
        secp256k1_scalar q;
        int ret;
        get_fe(&n, r);
        get_fe(&d, r + 56);
        get_sc(&q, r + 120);
        memset(&res, 0, sizeof(res));
        ret = secp256k1_ecmult_const_xonly(&res, &n, get64(r + 112) ? NULL : &d, &q, (int)get64(r + 152));
        put64(o, (uint64_t)(int64_t)ret);
        if (ret) put_fe(o + 8, &res);
        break;
    }
    case M_FRAC: {
        secp256k1_fe u, t, xn, xd;
        get_fe(&u, r);
        get_fe(&t, r + 56);
        secp256k1_ellswift_xswiftec_frac_var(&xn, &xd, &u, &t);
        put_fe(o, &xn);
        put_fe(o + 56, &xd);
        break;
    }
    case M_DECODE: {
        secp256k1_pubkey pk;
        if (secp256k1_ellswift_decode(secp256k1_context_static, &pk, r) != 1) abort();
        memcpy(o, pk.data, 64);
        break;
    }
    case M_XDH: {
        unsigned char out[32];
        int ret = secp256k1_ellswift_xdh(secp256k1_context_static, out, r, r + 64, r + 128, (int)get64(r + 160), copy_x, NULL);
        memcpy(o, out, 32);
        put64(o + 32, (uint64_t)(int64_t)ret);
        break;
    }
    case M_RECOVER: {
        secp256k1_ecdsa_recoverable_signature sig;
        secp256k1_pubkey pk;
        int ret;
        memcpy(sig.data, r, 65);
        ret = secp256k1_ecdsa_recover(secp256k1_context_static, &pk, &sig, r + 65);
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, pk.data, 64);
        break;
    }
    case M_INV: {
        secp256k1_fe x, u, t;
        int ret;
        get_fe(&x, r);
        get_fe(&u, r + 56);
        memset(&t, 0, sizeof(t));
        ret = secp256k1_ellswift_xswiftec_inv_var(&t, &x, &u, (int)(int64_t)get64(r + 112));
        put64(o, (uint64_t)(int64_t)ret);
        if (ret) put_fe(o + 8, &t);
        break;
    }
    default: {
        secp256k1_ecdsa_recoverable_signature sig;
        int ret;
        memset(sig.data, 0xaa, 65);
        ret = secp256k1_ecdsa_recoverable_signature_parse_compact(secp256k1_context_static, &sig, r, (int)(int64_t)get64(r + 64));
        put64(o, (uint64_t)(int64_t)ret);
        memcpy(o + 8, sig.data, 65);
        break;
    }
    }
}

SECP_AREA_DEFINE(magconst, magconst_subs, magconst_init, magconst_gen, magconst_run)
