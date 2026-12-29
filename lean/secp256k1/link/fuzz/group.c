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
    rfe x, y;
    int64_t inf;
} rge;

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

static void put_rge(unsigned char *p, const rge *a) {
    put_rfe(p, &a->x);
    put_rfe(p + 56, &a->y);
    put64(p + 112, (uint64_t)a->inf);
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

static void get_ge(secp256k1_ge *r, const unsigned char *p) {
    get_fe(&r->x, p);
    get_fe(&r->y, p + 56);
    r->infinity = (int)(int64_t)get64(p + 112);
}

static void put_ge(unsigned char *p, const secp256k1_ge *a) {
    put_fe(p, &a->x);
    put_fe(p + 56, &a->y);
    put64(p + 112, (uint64_t)(int64_t)a->infinity);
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

static void get_st(secp256k1_fe_storage *r, const unsigned char *p) {
    int i;
    for (i = 0; i < 4; ++i) r->n[i] = get64(p + 8 * i);
}

static void put_st(unsigned char *p, const secp256k1_fe_storage *a) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, a->n[i]);
}

static uint64_t pick(void) { return fin_u8(secp_f); }

static uint64_t rnd_bits(int b) {
    return b >= 64 ? rnd() : (rnd() & (((uint64_t)1 << b) - 1));
}

static void fe_rnd(secp256k1_fe *r) {
    unsigned char b[32];
    int i;
    do {
        uint64_t sel = pick() % 16;
        for (i = 0; i < 32; ++i) b[i] = fin_u8(secp_f);
        if (sel == 0) memset(b, 0, 32);
        if (sel == 1) { memset(b, 0, 32); b[31] = (unsigned char)(1 + pick() % 3); }
        if (sel == 2) { memset(b, 0xFF, 32); b[27] = 0xFE; b[30] = 0xFC; b[31] = (unsigned char)(0x2E - pick() % 3); }
    } while (!secp256k1_fe_set_b32_limit(r, b));
}

static void fe_rnd_nz(secp256k1_fe *r) {
    int k;
    for (k = 0; k < 8; ++k) {
        fe_rnd(r);
        if (!secp256k1_fe_normalizes_to_zero_var(r)) return;
    }
    secp256k1_fe_set_int(r, 1);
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
    if ((o->n[0] | o->n[1] | o->n[2] | o->n[3] | o->n[4]) == 0 && (pick() % 4) == 0) {
        o->mag = 0;
        o->norm = (int64_t)(pick() & 1);
        return;
    }
    sel = pick() % 4;
    if (sel == 0 || maxm < 1) {
        if (maxm < 1) o->mag = 1;
        return;
    }
    m = 1 + (int)(pick() % (uint64_t)maxm);
    if (sel == 1) m = maxm;
    k = (int)(pick() % (uint64_t)(2 * m));
    for (i = 0; i < 5; ++i) o->n[i] += (uint64_t)k * PL[i];
    if (m >= 2 && (pick() & 1)) {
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
    uint64_t sel = pick() % 6;
    for (i = 0; i < 5; ++i) {
        switch (sel) {
        case 0: a->n[i] = rnd(); break;
        case 1: a->n[i] = rnd_bits(i == 4 ? 52 : 56); break;
        case 2: a->n[i] = (pick() & 1) ? UINT64_MAX : 0; break;
        case 3: a->n[i] = rnd_bits((int)(pick() % 65)); break;
        default: a->n[i] = rnd_bits(i == 4 ? 49 : 53); break;
        }
    }
    a->mag = 0;
    a->norm = 0;
}

static void point7(secp256k1_fe *x, secp256k1_fe *y) {
    secp256k1_fe c, t;
    int k;
    for (k = 0;; ++k) {
        if (k < 8) fe_rnd(x);
        else {
            secp256k1_fe_add_int(x, 1);
            secp256k1_fe_normalize_var(x);
        }
        secp256k1_fe_sqr(&c, x);
        secp256k1_fe_mul(&c, &c, x);
        secp256k1_fe_add_int(&c, 7);
        if (secp256k1_fe_sqrt(y, &c)) break;
    }
    secp256k1_fe_normalize_var(y);
    if (pick() & 1) {
        t = *y;
        secp256k1_fe_negate(y, &t, 1);
        secp256k1_fe_normalize_var(y);
    }
}

static void scale(secp256k1_fe *x, secp256k1_fe *y, const secp256k1_fe *c) {
    secp256k1_fe c2, c3;
    secp256k1_fe_sqr(&c2, c);
    secp256k1_fe_mul(&c3, &c2, c);
    secp256k1_fe_mul(x, x, &c2);
    secp256k1_fe_mul(y, y, &c3);
    secp256k1_fe_normalize_var(x);
    secp256k1_fe_normalize_var(y);
}

static secp256k1_fe curve_c;

static void new_curve(void) {
    if (pick() % 3 == 0) secp256k1_fe_set_int(&curve_c, 1);
    else fe_rnd_nz(&curve_c);
}

static void aff_on(secp256k1_fe *x, secp256k1_fe *y) {
    point7(x, y);
    scale(x, y, &curve_c);
}

static void jac_of(secp256k1_fe *X, secp256k1_fe *Y, secp256k1_fe *Z, const secp256k1_fe *x, const secp256k1_fe *y) {
    secp256k1_fe z2, z3;
    if (pick() % 4 == 0) secp256k1_fe_set_int(Z, 1);
    else fe_rnd_nz(Z);
    secp256k1_fe_sqr(&z2, Z);
    secp256k1_fe_mul(&z3, &z2, Z);
    secp256k1_fe_mul(X, x, &z2);
    secp256k1_fe_mul(Y, y, &z3);
}

static void valid_ge(rge *g, const secp256k1_fe *x, const secp256k1_fe *y, int inf) {
    spread(&g->x, x, 4);
    spread(&g->y, y, 3);
    g->inf = inf;
}

static void valid_gej(rgej *g, const secp256k1_fe *X, const secp256k1_fe *Y, const secp256k1_fe *Z, int inf) {
    spread(&g->x, X, 4);
    spread(&g->y, Y, 4);
    spread(&g->z, Z, 1);
    g->inf = inf;
}

static void rnd_ge(rge *g, int verify, int allow_inf) {
    secp256k1_fe x, y;
    uint64_t sel = pick() % 8;
    if (!verify && sel == 0) {
        any_rfe(&g->x);
        any_rfe(&g->y);
        g->inf = (pick() & 1) ? (int64_t)(pick() % 5) - 2 : 0;
        return;
    }
    if (sel == 1) { fe_rnd(&x); fe_rnd(&y); }
    else aff_on(&x, &y);
    valid_ge(g, &x, &y, allow_inf && (pick() % 8 == 0));
}

static void rnd_gej(rgej *g, int verify, int allow_inf) {
    secp256k1_fe x, y, X, Y, Z;
    uint64_t sel = pick() % 8;
    if (!verify && sel == 0) {
        any_rfe(&g->x);
        any_rfe(&g->y);
        any_rfe(&g->z);
        g->inf = (pick() & 1) ? (int64_t)(pick() % 5) - 2 : 0;
        return;
    }
    if (sel == 1) { fe_rnd(&X); fe_rnd(&Y); fe_rnd(&Z); }
    else { aff_on(&x, &y); jac_of(&X, &Y, &Z, &x, &y); }
    valid_gej(g, &X, &Y, &Z, allow_inf && (pick() % 8 == 0));
}

static void rnd_fe(rfe *a, int verify, int maxm) {
    secp256k1_fe x;
    if (!verify && pick() % 4 == 0) { any_rfe(a); return; }
    fe_rnd(&x);
    spread(a, &x, maxm);
}

static void pair_gej_ge(rgej *a, rge *b, int verify, const secp256k1_fe *zinv) {
    secp256k1_fe x, y, bx, by, X, Y, Z, t;
    uint64_t sel = pick() % 8;
    aff_on(&x, &y);
    if (zinv) {
        secp256k1_fe ci;
        secp256k1_fe_inv(&ci, zinv);
        bx = x; by = y;
        scale(&bx, &by, &ci);
    } else {
        bx = x; by = y;
    }
    if (sel == 0) {
        aff_on(&x, &y);
    } else if (sel == 1) {
        t = y;
        secp256k1_fe_negate(&y, &t, 1);
        secp256k1_fe_normalize_var(&y);
    }
    jac_of(&X, &Y, &Z, &x, &y);
    valid_gej(a, &X, &Y, &Z, 0);
    valid_ge(b, &bx, &by, 0);
    if (sel == 2) {
        rnd_gej(a, verify, 1);
        a->inf = 1;
        if (pick() % 4 == 0) b->inf = 1;
    }
    if (sel == 3) { rnd_ge(b, verify, 1); b->inf = 1; }
    if (sel == 4) {
        rnd_gej(a, verify, 0);
        rnd_ge(b, verify, 0);
    }
    if (!verify && sel == 5) {
        rnd_gej(a, 0, 1);
        rnd_ge(b, 0, 1);
    }
}

enum {
    G_GSETGEJZINV,
    G_GSETGEZINV,
    G_GSETXY,
    G_GISINF,
    G_GNEG,
    G_GSETINF,
    G_GJSETINF,
    G_GSETGEJ,
    G_GSETGEJVAR,
    G_GSETXO,
    G_GJSETGE,
    G_GJEQX,
    G_GJNEG,
    G_GJISINF,
    G_GVALID,
    G_GJDBL,
    G_GJDBLVAR,
    G_GJADDGE,
    G_GJADDZINV,
    G_GJRESCALE,
    G_GGLOBALZ,
    G_GMULLAMBDA,
    G_GTOSTOR,
    G_GFROMSTOR
};

static const struct secp_sub group_subs[] = {
    {"gsetgejzinv", 232, 120},
    {"gsetgezinv", 176, 120},
    {"gsetxy", 112, 120},
    {"gisinf", 120, 8},
    {"gneg", 120, 120},
    {"gsetinf", 8, 120},
    {"gjsetinf", 8, 176},
    {"gsetgej", 176, 296},
    {"gsetgejvar", 176, 296},
    {"gsetxo", 64, 128},
    {"gjsetge", 120, 176},
    {"gjeqx", 232, 8},
    {"gjneg", 176, 176},
    {"gjisinf", 176, 8},
    {"gvalid", 120, 8},
    {"gjdbl", 176, 176},
    {"gjdblvar", 240, 232},
    {"gjaddge", 360, 232},
    {"gjaddzinv", 352, 176},
    {"gjrescale", 232, 176},
    {"gglobalz", 1416, 960},
    {"gmullambda", 120, 120},
    {"gtostor", 120, 64},
    {"gfromstor", 64, 120}
};

static void group_init(void) {}

static int group_gen(int sub, unsigned char *rec) {
    int verify = (int)(fin_u8(secp_f) & 1);
    rge g;
    rgej j;
    rfe f;
    new_curve();
    if (sub == G_GSETGEJZINV) {
        rnd_gej(&j, verify, !verify);
        rnd_fe(&f, verify, 8);
        put_rgej(rec, &j);
        put_rfe(rec + 176, &f);
    } else if (sub == G_GSETGEZINV) {
        rnd_ge(&g, verify, !verify);
        rnd_fe(&f, verify, 8);
        put_rge(rec, &g);
        put_rfe(rec + 120, &f);
    } else if (sub == G_GSETXY) {
        rfe y;
        rnd_fe(&f, verify, 4);
        rnd_fe(&y, verify, 3);
        put_rfe(rec, &f);
        put_rfe(rec + 56, &y);
    } else if (sub == G_GISINF || sub == G_GNEG || sub == G_GJSETGE ||
               sub == G_GVALID || sub == G_GMULLAMBDA) {
        rnd_ge(&g, verify, 1);
        put_rge(rec, &g);
    } else if (sub == G_GTOSTOR) {
        rnd_ge(&g, verify, !verify);
        put_rge(rec, &g);
    } else if (sub == G_GSETINF || sub == G_GJSETINF) {
        put64(rec, 0);
    } else if (sub == G_GSETGEJ || sub == G_GSETGEJVAR || sub == G_GJNEG ||
               sub == G_GJISINF || sub == G_GJDBL) {
        rnd_gej(&j, verify, 1);
        put_rgej(rec, &j);
    } else if (sub == G_GSETXO) {
        put64(rec + 56, verify || (pick() & 1) ? pick() & 1 : (uint64_t)((int64_t)(pick() % 5) - 2));
        rnd_fe(&f, verify, 4);
        put_rfe(rec, &f);
    } else if (sub == G_GJEQX) {
        secp256k1_fe x, y, X, Y, Z;
        int rep = pick() % 4 == 0;
        if (rep) rnd_gej(&j, verify, !verify);
        aff_on(&x, &y);
        if (!rep) {
            jac_of(&X, &Y, &Z, &x, &y);
            valid_gej(&j, &X, &Y, &Z, 0);
        }
        if (pick() & 1) spread(&f, &x, 8);
        else rnd_fe(&f, verify, 8);
        put_rfe(rec, &f);
        put_rgej(rec + 56, &j);
    } else if (sub == G_GJDBLVAR) {
        put64(rec + 176, pick() & 1);
        rnd_gej(&j, verify, 1);
        rnd_fe(&f, verify, 32);
        put_rgej(rec, &j);
        put_rfe(rec + 184, &f);
    } else if (sub == G_GJADDGE) {
        uint64_t flag = pick() & 1;
        pair_gej_ge(&j, &g, verify, NULL);
        rnd_fe(&f, verify, 32);
        if (verify && j.inf) flag = 0;
        put_rgej(rec, &j);
        put_rge(rec + 176, &g);
        put64(rec + 296, flag);
        put_rfe(rec + 304, &f);
    } else if (sub == G_GJADDZINV) {
        secp256k1_fe zi;
        zi = curve_c;
        pair_gej_ge(&j, &g, verify, &zi);
        if (pick() % 8 == 0) rnd_fe(&f, verify, 8);
        else spread(&f, &zi, 8);
        put_rgej(rec, &j);
        put_rge(rec + 176, &g);
        put_rfe(rec + 296, &f);
    } else if (sub == G_GJRESCALE) {
        secp256k1_fe s;
        rnd_gej(&j, verify, 1);
        if (verify || (pick() & 3)) { fe_rnd_nz(&s); spread(&f, &s, 8); }
        else rnd_fe(&f, verify, 8);
        put_rgej(rec, &j);
        put_rfe(rec + 176, &f);
    } else if (sub == G_GGLOBALZ) {
        uint64_t len = pick() % 9, i;
        put64(rec, len);
        for (i = 0; i < len; ++i) {
            rnd_ge(&g, verify, !verify);
            rnd_fe(&f, verify, 8);
            put_rge(rec + 8 + 120 * i, &g);
            put_rfe(rec + 968 + 56 * i, &f);
        }
    } else if (sub == G_GFROMSTOR) {
        secp256k1_fe x, y;
        secp256k1_fe_storage sx, sy;
        int i;
        fe_rnd(&x);
        fe_rnd(&y);
        if (!verify && (pick() & 1)) {
            for (i = 0; i < 4; ++i) { sx.n[i] = rnd(); sy.n[i] = (pick() & 1) ? UINT64_MAX : rnd(); }
        } else {
            secp256k1_fe_to_storage(&sx, &x);
            secp256k1_fe_to_storage(&sy, &y);
        }
        put_st(rec, &sx);
        put_st(rec + 32, &sy);
    }
    return 1;
}

static void group_run(int sub, const unsigned char *rec, unsigned char *res) {
    secp256k1_ge a, r;
    secp256k1_gej aj, rj;
    secp256k1_fe f, rz;
    if (sub == G_GSETGEJZINV) {
        get_gej(&aj, rec);
        get_fe(&f, rec + 176);
        secp256k1_ge_set_gej_zinv(&r, &aj, &f);
        put_ge(res, &r);
    } else if (sub == G_GSETGEZINV) {
        get_ge(&a, rec);
        get_fe(&f, rec + 120);
        secp256k1_ge_set_ge_zinv(&r, &a, &f);
        put_ge(res, &r);
    } else if (sub == G_GSETXY) {
        secp256k1_fe y;
        get_fe(&f, rec);
        get_fe(&y, rec + 56);
        secp256k1_ge_set_xy(&r, &f, &y);
        put_ge(res, &r);
    } else if (sub == G_GISINF) {
        get_ge(&a, rec);
        put64(res, (uint64_t)(int64_t)secp256k1_ge_is_infinity(&a));
    } else if (sub == G_GNEG) {
        get_ge(&a, rec);
        secp256k1_ge_neg(&r, &a);
        put_ge(res, &r);
    } else if (sub == G_GSETINF) {
        secp256k1_ge_set_infinity(&r);
        put_ge(res, &r);
    } else if (sub == G_GJSETINF) {
        secp256k1_gej_set_infinity(&rj);
        put_gej(res, &rj);
    } else if (sub == G_GSETGEJ) {
        get_gej(&aj, rec);
        secp256k1_ge_set_gej(&r, &aj);
        put_ge(res, &r);
        put_gej(res + 120, &aj);
    } else if (sub == G_GSETGEJVAR) {
        get_gej(&aj, rec);
        secp256k1_ge_set_gej_var(&r, &aj);
        put_ge(res, &r);
        put_gej(res + 120, &aj);
    } else if (sub == G_GSETXO) {
        int ret;
        get_fe(&f, rec);
        ret = secp256k1_ge_set_xo_var(&r, &f, (int)(int64_t)get64(rec + 56));
        put_ge(res, &r);
        put64(res + 120, (uint64_t)(int64_t)ret);
    } else if (sub == G_GJSETGE) {
        get_ge(&a, rec);
        secp256k1_gej_set_ge(&rj, &a);
        put_gej(res, &rj);
    } else if (sub == G_GJEQX) {
        get_fe(&f, rec);
        get_gej(&aj, rec + 56);
        put64(res, (uint64_t)(int64_t)secp256k1_gej_eq_x_var(&f, &aj));
    } else if (sub == G_GJNEG) {
        get_gej(&aj, rec);
        secp256k1_gej_neg(&rj, &aj);
        put_gej(res, &rj);
    } else if (sub == G_GJISINF) {
        get_gej(&aj, rec);
        put64(res, (uint64_t)(int64_t)secp256k1_gej_is_infinity(&aj));
    } else if (sub == G_GVALID) {
        get_ge(&a, rec);
        put64(res, (uint64_t)(int64_t)secp256k1_ge_is_valid_var(&a));
    } else if (sub == G_GJDBL) {
        get_gej(&aj, rec);
        secp256k1_gej_double(&rj, &aj);
        put_gej(res, &rj);
    } else if (sub == G_GJDBLVAR) {
        get_gej(&aj, rec);
        get_fe(&rz, rec + 184);
        secp256k1_gej_double_var(&rj, &aj, get64(rec + 176) ? &rz : NULL);
        put_gej(res, &rj);
        put_fe(res + 176, &rz);
    } else if (sub == G_GJADDGE) {
        get_gej(&aj, rec);
        get_ge(&a, rec + 176);
        get_fe(&rz, rec + 304);
        secp256k1_gej_add_ge_var(&rj, &aj, &a, get64(rec + 296) ? &rz : NULL);
        put_gej(res, &rj);
        put_fe(res + 176, &rz);
    } else if (sub == G_GJADDZINV) {
        get_gej(&aj, rec);
        get_ge(&a, rec + 176);
        get_fe(&f, rec + 296);
        secp256k1_gej_add_zinv_var(&rj, &aj, &a, &f);
        put_gej(res, &rj);
    } else if (sub == G_GJRESCALE) {
        get_gej(&aj, rec);
        get_fe(&f, rec + 176);
        secp256k1_gej_rescale(&aj, &f);
        put_gej(res, &aj);
    } else if (sub == G_GGLOBALZ) {
        secp256k1_ge t[8];
        secp256k1_fe zr[8];
        size_t len = (size_t)get64(rec), i;
        memset(t, 0, sizeof(t));
        for (i = 0; i < len; ++i) {
            get_ge(&t[i], rec + 8 + 120 * i);
            get_fe(&zr[i], rec + 968 + 56 * i);
        }
        secp256k1_ge_table_set_globalz(len, t, zr);
        memset(res, 0, 960);
        for (i = 0; i < len; ++i) put_ge(res + 120 * i, &t[i]);
    } else if (sub == G_GMULLAMBDA) {
        get_ge(&a, rec);
        secp256k1_ge_mul_lambda(&r, &a);
        put_ge(res, &r);
    } else if (sub == G_GTOSTOR) {
        secp256k1_ge_storage s;
        get_ge(&a, rec);
        secp256k1_ge_to_storage(&s, &a);
        put_st(res, &s.x);
        put_st(res + 32, &s.y);
    } else if (sub == G_GFROMSTOR) {
        secp256k1_ge_storage s;
        get_st(&s.x, rec);
        get_st(&s.y, rec + 32);
        secp256k1_ge_from_storage(&r, &s);
        put_ge(res, &r);
    }
}

SECP_AREA_DEFINE(group, group_subs, group_init, group_gen, group_run)
