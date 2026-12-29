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

static uint64_t parity_at(uint64_t zeta, uint64_t f, uint64_t g, int k) {
    int i;
    for (i = 0; i < k; ++i) {
        if ((zeta >> 63) && (g & 1)) {
            uint64_t nf = g;
            zeta = 0 - zeta - 2;
            g = (g - f) >> 1;
            f = nf;
        } else if (g & 1) {
            zeta -= 1;
            g = (g + f) >> 1;
        } else {
            zeta -= 1;
            g >>= 1;
        }
    }
    return g & 1;
}

static uint64_t with_pattern(uint64_t zeta, uint64_t f0, const int *pat, uint64_t high) {
    uint64_t g0 = 0;
    int k;
    for (k = 0; k < 59; ++k) {
        if ((int)parity_at(zeta, f0, g0, k) != pat[k]) g0 ^= (uint64_t)1 << k;
    }
    return g0 | (high << 59);
}

typedef secp256k1_modinv64_signed62 s62;

static const int64_t L62 = (int64_t)(UINT64_MAX >> 2);

static void s62_norm(s62 *a) {
    int i;
    for (i = 0; i < 4; ++i) {
        a->v[i + 1] += a->v[i] >> 62;
        a->v[i] &= L62;
    }
}

static void s62_add(s62 *r, const s62 *a, const s62 *b) {
    int i;
    for (i = 0; i < 5; ++i) r->v[i] = a->v[i] + b->v[i];
    s62_norm(r);
}

static void s62_sub(s62 *r, const s62 *a, const s62 *b) {
    int i;
    for (i = 0; i < 5; ++i) r->v[i] = a->v[i] - b->v[i];
    s62_norm(r);
}

static int s62_cmp(const s62 *a, const s62 *b) {
    int i;
    for (i = 4; i >= 0; --i) {
        if (a->v[i] < b->v[i]) return -1;
        if (a->v[i] > b->v[i]) return 1;
    }
    return 0;
}

static void s62_small(s62 *r, int64_t x) {
    r->v[0] = x;
    r->v[1] = r->v[2] = r->v[3] = r->v[4] = 0;
    s62_norm(r);
}

static int s62_iszero(const s62 *a) {
    return (a->v[0] | a->v[1] | a->v[2] | a->v[3] | a->v[4]) == 0;
}

static void s62_rnd_below(s62 *r, const s62 *m) {
    int top = 4, bits = 0, i;
    while (top > 0 && m->v[top] == 0) top--;
    while (bits < 62 && (m->v[top] >> bits) != 0) bits++;
    do {
        for (i = 0; i < 5; ++i) r->v[i] = 0;
        for (i = 0; i < top; ++i) r->v[i] = (int64_t)(rnd() & (uint64_t)L62);
        r->v[top] = (int64_t)(rnd() & ((bits >= 62) ? (uint64_t)L62 : (((uint64_t)1 << bits) - 1)));
        if (rnd() & 1) {
            int k = (int)(rnd() % (62 * top + bits + 1));
            for (i = 0; i < 5; ++i) {
                int lo = 62 * i;
                if (k <= lo) r->v[i] = 0;
                else if (k < lo + 62) r->v[i] &= (int64_t)(((uint64_t)1 << (k - lo)) - 1);
            }
        }
    } while (s62_cmp(r, m) >= 0);
}

static void s62_to_u256(uint64_t w[4], const s62 *a) {
    w[0] = (uint64_t)a->v[0] | ((uint64_t)a->v[1] << 62);
    w[1] = ((uint64_t)a->v[1] >> 2) | ((uint64_t)a->v[2] << 60);
    w[2] = ((uint64_t)a->v[2] >> 4) | ((uint64_t)a->v[3] << 58);
    w[3] = ((uint64_t)a->v[3] >> 6) | ((uint64_t)a->v[4] << 56);
}

static int u256_cmp(const uint64_t a[4], const uint64_t b[4]) {
    int i;
    for (i = 3; i >= 0; --i) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static int coprime(const s62 *x, const s62 *m) {
    uint64_t a[4], b[4], t[4];
    int i;
    s62_to_u256(a, x);
    s62_to_u256(b, m);
    if ((a[0] | a[1] | a[2] | a[3]) == 0) return (b[0] == 1 && (b[1] | b[2] | b[3]) == 0);
    for (;;) {
        while ((a[0] & 1) == 0) {
            for (i = 0; i < 3; ++i) a[i] = (a[i] >> 1) | (a[i + 1] << 63);
            a[3] >>= 1;
        }
        if ((a[0] | a[1] | a[2] | a[3]) == 0) break;
        if (u256_cmp(a, b) < 0) {
            for (i = 0; i < 4; ++i) { t[i] = a[i]; a[i] = b[i]; b[i] = t[i]; }
        }
        {
            uint64_t br = 0;
            for (i = 0; i < 4; ++i) {
                uint64_t ai = a[i], d = ai - b[i] - br;
                br = (ai < b[i]) || (ai - b[i] < br);
                a[i] = d;
            }
        }
        if ((a[0] | a[1] | a[2] | a[3]) == 0) break;
    }
    return b[0] == 1 && (b[1] | b[2] | b[3]) == 0;
}

static uint64_t inv62(int64_t m0) {
    uint64_t x = (uint64_t)m0, y = x;
    int i;
    for (i = 0; i < 6; ++i) y *= 2 - x * y;
    return y & (UINT64_MAX >> 2);
}

static const secp256k1_modinv64_modinfo mod_p = {{{-0x1000003D1LL, 0, 0, 0, 256}}, 0x27C7F6E22DDACACFLL};
static const secp256k1_modinv64_modinfo mod_n = {{{0x3FD25E8CD0364141LL, 0x2ABB739ABD2280EELL, -0x15LL, 0, 256}}, 0x34F20099AA774EC1LL};

static void gen_modulus(secp256k1_modinv64_modinfo *mi, int pick) {
    s62 m;
    int bits, i;
    if (pick == 0) { *mi = mod_p; return; }
    if (pick == 1) { *mi = mod_n; return; }
    if (pick == 2) {
        s62_small(&m, 3);
    } else if (pick == 3) {
        for (i = 0; i < 4; ++i) m.v[i] = L62;
        m.v[4] = 255;
    } else {
        bits = pick == 8 ? 2 + (int)(rnd() % 61) : pick == 9 ? 63 + (int)(rnd() % 62) : 2 + (int)(rnd() % 255);
        for (i = 0; i < 5; ++i) {
            int lo = 62 * i;
            if (bits <= lo) m.v[i] = 0;
            else if (bits >= lo + 62) m.v[i] = (int64_t)(rnd() & (uint64_t)L62);
            else m.v[i] = (int64_t)(rnd() & (((uint64_t)1 << (bits - lo)) - 1));
        }
        for (i = 4; i >= 0; --i) {
            int lo = 62 * i;
            if (bits > lo && bits <= lo + 62) { m.v[i] |= (int64_t)1 << (bits - lo - 1); break; }
        }
        m.v[0] |= 1;
        if (m.v[1] == 0 && m.v[2] == 0 && m.v[3] == 0 && m.v[4] == 0 && m.v[0] < 3) m.v[0] = 3;
        if ((rnd() & 1) && m.v[0] > 0) {
            for (i = 1; i < 5; ++i) if (m.v[i] != 0) break;
            if (i < 5 && i == 1 && m.v[1] < L62) { m.v[0] -= (int64_t)1 << 62; m.v[1] += 1; }
        }
    }
    mi->modulus = m;
    mi->modulus_inv62 = inv62(m.v[0]);
}

static void canon_modulus(s62 *m, const secp256k1_modinv64_modinfo *mi) {
    *m = mi->modulus;
    s62_norm(m);
}

static int64_t rnd_limb(void) {
    switch (rnd() & 7) {
    case 0: return L62;
    case 1: return -L62;
    case 2: return 0;
    case 3: return (int64_t)(rnd() % 5) - 2;
    case 4: return L62 - (int64_t)(rnd() & 3);
    default: return (int64_t)(rnd() % (2 * (uint64_t)L62 + 1)) - L62;
    }
}

static void rnd_trans_bounded(secp256k1_modinv64_trans2x2 *t) {
    const int64_t P = (int64_t)1 << 62;
    int64_t a, b;
    int k;
    for (k = 0; k < 2; ++k) {
        switch (rnd() % 6) {
        case 0: a = P; b = 0; break;
        case 1: a = -P; b = 0; break;
        case 2: a = P / 2; b = (rnd() & 1) ? P / 2 : -P / 2; break;
        case 3: a = (int64_t)(rnd() % (uint64_t)(P + 1)); b = P - a; break;
        default: a = (int64_t)(rnd() % (2 * (uint64_t)P + 1)) - P; b = (int64_t)(rnd() % (2 * (uint64_t)(P - (a < 0 ? -a : a)) + 1)) - (P - (a < 0 ? -a : a)); break;
        }
        if (rnd() & 1) { int64_t c = a; a = b; b = c; }
        if (rnd() & 1) a = -a;
        if (rnd() & 1) b = -b;
        if (k == 0) { t->u = a; t->v = b; } else { t->q = a; t->r = b; }
    }
}

static void put_s62(unsigned char *p, const s62 *a) {
    int i;
    for (i = 0; i < 5; ++i) put64(p + 8 * i, (uint64_t)a->v[i]);
}

static void get_s62(s62 *a, const unsigned char *p) {
    int i;
    for (i = 0; i < 5; ++i) a->v[i] = (int64_t)get64(p + 8 * i);
}

static void put_trans(unsigned char *p, const secp256k1_modinv64_trans2x2 *t) {
    put64(p, (uint64_t)t->u);
    put64(p + 8, (uint64_t)t->v);
    put64(p + 16, (uint64_t)t->q);
    put64(p + 24, (uint64_t)t->r);
}

static void get_trans(secp256k1_modinv64_trans2x2 *t, const unsigned char *p) {
    t->u = (int64_t)get64(p);
    t->v = (int64_t)get64(p + 8);
    t->q = (int64_t)get64(p + 16);
    t->r = (int64_t)get64(p + 24);
}

static void put_mi(unsigned char *p, const secp256k1_modinv64_modinfo *mi) {
    put_s62(p, &mi->modulus);
    put64(p + 40, mi->modulus_inv62);
}

static void get_mi(secp256k1_modinv64_modinfo *mi, const unsigned char *p) {
    get_s62(&mi->modulus, p);
    mi->modulus_inv62 = get64(p + 40);
}

static void rnd_s62_limbs(s62 *a) {
    int i;
    for (i = 0; i < 5; ++i) a->v[i] = rnd_limb();
}

static void rnd_in_range(s62 *a, const s62 *m, int lo2) {
    s62 x, k;
    switch (rnd() % 8) {
    case 0: s62_small(&k, 1); s62_sub(a, m, &k); break;
    case 1: s62_small(a, 0); break;
    case 2: s62_small(&k, 1); s62_add(&x, m, m); s62_sub(a, &k, &x); if (!lo2) s62_add(a, a, m); break;
    case 3: s62_small(&k, 0); s62_sub(a, &k, m); if (!lo2) s62_small(a, 0); break;
    case 4: s62_small(&k, 1); s62_sub(&x, &k, m); *a = x; break;
    default:
        s62_rnd_below(&x, m);
        if (lo2 && (rnd() & 1)) {
            s62_small(&k, 0);
            s62_sub(&x, &k, &x);
            if (rnd() & 1) s62_sub(&x, &x, m);
            s62_small(&k, 1);
            s62_add(&x, &x, &k);
        }
        *a = x;
        break;
    }
}

static int64_t rnd_eta_var(int verify) {
    static const int64_t etas[] = {-684, -683, -623, -622, -62, -61, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 61, 62, 622, 623, 683, 684};
    static const int64_t wide[] = {-746, -745, 745, 746, -2147483000LL, 2147483000LL, ((int64_t)1 << 32) + 100,
        ((int64_t)1 << 40) + 2147483000LL, ((int64_t)1 << 62) + 70, ((int64_t)1 << 33) + 62};
    uint64_t sel = rnd() % 8;
    if (sel == 0) return etas[rnd() % (sizeof(etas) / sizeof(etas[0]))];
    if (verify || sel < 4) return (int64_t)(rnd() % 1369) - 684;
    if (sel == 4) return wide[rnd() % (sizeof(wide) / sizeof(wide[0]))];
    if (sel == 5) return (int64_t)(rnd() % ((1ULL << 32) - 2000)) - (((int64_t)1 << 31) - 1000);
    if (sel == 6) return (int64_t)((1 + rnd() % (1ULL << 29)) << 32) + 62 + (int64_t)(rnd() % ((1ULL << 31) - 200));
    return (int64_t)(rnd() % 4001) - 2000;
}

static uint64_t rnd_g_var(uint64_t f0) {
    static const uint64_t gsv[] = {0, 1, 2, 3, 1ULL << 61, 1ULL << 62, 1ULL << 63, (1ULL << 62) - 1, 0xFFFFFFFFFFFFFFFFULL,
        0xFFFFFFFFFFFFFFFEULL, 0x5555555555555555ULL, 0xAAAAAAAAAAAAAAAAULL};
    switch (rnd() % 8) {
    case 0: return gsv[rnd() % (sizeof(gsv) / sizeof(gsv[0]))];
    case 1: return rnd() & rnd() & rnd();
    case 2: return rnd() | rnd() | rnd();
    case 3: return rnd() << (rnd() % 64);
    case 4: return f0 * (rnd() & 63);
    case 5: return 0 - f0 * (rnd() & 0xFFFF);
    default: return rnd();
    }
}

static uint64_t rnd_f_var(void) {
    static const uint64_t fsv[] = {1, 3, 5, 7, 9, 15, 0x3FFFFFFEFFFFFC2FULL, 0x3FD25E8CD0364141ULL, (1ULL << 62) - 1,
        (1ULL << 63) + 1, 0xFFFFFFFFFFFFFFFFULL, 0x5555555555555555ULL, 0xAAAAAAAAAAAAAAABULL, 0xC000000000000001ULL};
    if ((rnd() & 3) == 0) return fsv[rnd() % (sizeof(fsv) / sizeof(fsv[0]))];
    return rnd() | 1;
}

static int64_t rnd_jac(void) {
    return (rnd() & 3) == 0 ? (int64_t)(int32_t)(uint32_t)rnd() : (int64_t)(rnd() & 1);
}

static int ds_gen(unsigned char *rec, int verify) {
    static const int64_t zetas[] = {
        INT64_MIN, INT64_MIN + 1, -((int64_t)1 << 62), -((int64_t)1 << 60), -600, -593, -592, -591, -533, -532,
        -531, -500, -100, -2, -1, 0, 1, 2, 100, 529, 530, 531, 589, 590, 591, 592, 593, 600,
        (int64_t)1 << 60, (int64_t)1 << 62, INT64_MAX - 1, INT64_MAX
    };
    static const uint64_t fs[] = {
        1, 3, 5, 7, 0x3FFFFFFEFFFFFC2FULL, 0x3FD25E8CD0364141ULL, (1ULL << 59) - 1, (1ULL << 59) + 1,
        (1ULL << 62) - 1, (1ULL << 62) + 1, (1ULL << 63) - 1, (1ULL << 63) + 1, 0xFFFFFFFFFFFFFFFFULL,
        0xFFFFFFFFFFFFFFFDULL, 0x5555555555555555ULL, 0xAAAAAAAAAAAAAAABULL, 0, 2, 1ULL << 63
    };
    static const uint64_t gs[] = {
        0, 1, 2, 3, 1ULL << 58, 1ULL << 59, (1ULL << 59) - 1, 1ULL << 62, (1ULL << 63) - 1, 1ULL << 63,
        (1ULL << 63) + 1, 0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFEULL, 0x5555555555555555ULL, 0xAAAAAAAAAAAAAAAAULL
    };
    uint64_t zeta, f0, g0;
    int pat[59];
    int p, k;
    if (rnd() & 1) {
        uint64_t bits;
        zeta = (uint64_t)zetas[rnd() % (sizeof(zetas) / sizeof(zetas[0]))];
        f0 = fs[rnd() % (sizeof(fs) / sizeof(fs[0]))];
        switch (rnd() % 4) {
        case 0: g0 = gs[rnd() % (sizeof(gs) / sizeof(gs[0]))]; break;
        case 1: g0 = f0; break;
        case 2: g0 = 0 - f0; break;
        default:
            p = (int)(rnd() % 14);
            bits = rnd();
            for (k = 0; k < 59; ++k) {
                switch (p) {
                case 0: pat[k] = 1; break;
                case 1: pat[k] = 0; break;
                case 2: pat[k] = k & 1; break;
                case 3: pat[k] = !(k & 1); break;
                case 4: pat[k] = k < 30; break;
                case 5: pat[k] = k >= 30; break;
                default: pat[k] = (int)((bits >> k) & 1); break;
                }
            }
            g0 = with_pattern(zeta, f0, pat, (rnd() & 1) ? (rnd() & 31) : 0);
            break;
        }
    } else {
        uint64_t sel = rnd();
        if (verify || (sel & 3) < 2) {
            zeta = (uint64_t)((int64_t)(rnd() % 1125) - 532);
        } else if ((sel & 3) == 2) {
            zeta = (uint64_t)((int64_t)(rnd() % ((1ULL << 61) + 1)) - ((int64_t)1 << 60));
        } else {
            zeta = rnd();
        }
        f0 = rnd();
        if (verify || ((sel >> 2) & 7) != 0) f0 |= 1;
        switch ((sel >> 5) & 7) {
        case 0: g0 = rnd() & rnd() & rnd(); break;
        case 1: g0 = rnd() | rnd() | rnd(); break;
        default: g0 = rnd(); break;
        }
    }
    put64(rec, zeta);
    put64(rec + 8, f0);
    put64(rec + 16, g0);
    return 1;
}

static int mi_gen(const char *mode, unsigned char *rec, int verify) {
    if (strcmp(mode, "divsteps") == 0) return ds_gen(rec, verify);
    if (strcmp(mode, "fg") == 0) {
        s62 f, g;
        secp256k1_modinv64_trans2x2 t;
        rnd_s62_limbs(&f);
        rnd_s62_limbs(&g);
        if (verify || (rnd() & 1)) {
            uint64_t sel = rnd() % 4;
            if (sel == 0) {
                f.v[0] |= 1;
                secp256k1_modinv64_divsteps_59((int64_t)(rnd() % 1125) - 532, (uint64_t)f.v[0], (uint64_t)g.v[0], &t);
            } else if (sel == 1) {
                int64_t P = (int64_t)1 << 62;
                t.u = (rnd() & 1) ? P : -P; t.v = 0; t.q = 0; t.r = (rnd() & 1) ? P : -P;
                if (rnd() & 1) { t.v = t.u; t.u = 0; }
                if (rnd() & 1) { t.q = t.r; t.r = 0; }
            } else if (sel == 2) {
                int64_t P = (int64_t)1 << 61;
                f.v[0] |= 1; g.v[0] |= 1;
                t.u = (rnd() & 1) ? P : -P; t.v = (rnd() & 1) ? P : -P;
                t.q = (rnd() & 1) ? P : -P; t.r = (rnd() & 1) ? P : -P;
            } else {
                f.v[0] |= 1;
                secp256k1_modinv64_divsteps_59((int64_t)(rnd() % 1125) - 532, (uint64_t)f.v[0], (uint64_t)g.v[0], &t);
                if (rnd() & 1) { f.v[0] = (rnd() & 1) ? L62 : -L62; f.v[0] |= 1; secp256k1_modinv64_divsteps_59(-1, (uint64_t)f.v[0], (uint64_t)g.v[0], &t); }
            }
        } else {
            rnd_trans_bounded(&t);
        }
        put_s62(rec, &f);
        put_s62(rec + 40, &g);
        put_trans(rec + 80, &t);
    } else if (strcmp(mode, "de") == 0) {
        secp256k1_modinv64_modinfo mi;
        s62 m, d, e;
        secp256k1_modinv64_trans2x2 t;
        gen_modulus(&mi, (int)(rnd() % 8));
        canon_modulus(&m, &mi);
        if (verify || (rnd() & 1)) {
            rnd_in_range(&d, &m, 1);
            rnd_in_range(&e, &m, 1);
        } else {
            rnd_s62_limbs(&d);
            rnd_s62_limbs(&e);
        }
        if (rnd() & 1) {
            secp256k1_modinv64_divsteps_59((int64_t)(rnd() % 1125) - 532, rnd() | 1, rnd(), &t);
        } else {
            rnd_trans_bounded(&t);
        }
        put_s62(rec, &d);
        put_s62(rec + 40, &e);
        put_trans(rec + 80, &t);
        put_mi(rec + 112, &mi);
    } else if (strcmp(mode, "norm") == 0) {
        secp256k1_modinv64_modinfo mi;
        s62 m, r;
        int64_t sign;
        gen_modulus(&mi, (int)(rnd() % 8));
        canon_modulus(&m, &mi);
        if (verify || (rnd() & 1)) {
            rnd_in_range(&r, &m, 1);
        } else {
            rnd_s62_limbs(&r);
        }
        switch (rnd() % 6) {
        case 0: sign = INT64_MIN; break;
        case 1: sign = -1; break;
        case 2: sign = 0; break;
        case 3: sign = 1; break;
        case 4: sign = INT64_MAX; break;
        default: sign = (int64_t)rnd(); break;
        }
        put_s62(rec, &r);
        put64(rec + 40, (uint64_t)sign);
        put_mi(rec + 48, &mi);
    } else if (strcmp(mode, "dvar") == 0) {
        int64_t eta = rnd_eta_var(verify);
        uint64_t f0 = rnd_f_var();
        put64(rec, (uint64_t)eta);
        put64(rec + 8, f0);
        put64(rec + 16, rnd_g_var(f0));
    } else if (strcmp(mode, "fgvar") == 0) {
        s62 f, g;
        secp256k1_modinv64_trans2x2 t;
        int64_t len = 1 + (int64_t)(rnd() % 5);
        int j;
        rnd_s62_limbs(&f);
        rnd_s62_limbs(&g);
        if (rnd() & 1) {
            for (j = (int)len; j < 5; ++j) { f.v[j] = (int64_t)rnd(); g.v[j] = (int64_t)rnd(); }
        }
        if ((rnd() & 7) == 0) f.v[rnd() % len] = -((int64_t)1 << 62);
        if ((rnd() & 7) == 0) g.v[rnd() % len] = (rnd() & 1) ? ((int64_t)1 << 62) : -((int64_t)1 << 62);
        if (verify || (rnd() & 1)) {
            f.v[0] = (f.v[0] == -((int64_t)1 << 62) || f.v[0] == ((int64_t)1 << 62)) ? 1 : (f.v[0] | 1);
            secp256k1_modinv64_divsteps_62_var((int64_t)(rnd() % 1369) - 684, (uint64_t)f.v[0], (uint64_t)g.v[0], &t);
        } else {
            rnd_trans_bounded(&t);
        }
        put64(rec, (uint64_t)len);
        put_s62(rec + 8, &f);
        put_s62(rec + 48, &g);
        put_trans(rec + 88, &t);
    } else if (strcmp(mode, "invvar") == 0) {
        secp256k1_modinv64_modinfo mi;
        s62 m, x, k;
        int tries = 0;
        do {
            gen_modulus(&mi, (int)(rnd() % 10));
            canon_modulus(&m, &mi);
            switch (rnd() % 10) {
            case 0: s62_small(&x, 0); break;
            case 1: s62_small(&x, 1); break;
            case 2: s62_small(&k, 1); s62_sub(&x, &m, &k); break;
            case 3: s62_small(&k, 2); s62_sub(&x, &m, &k); break;
            case 4: s62_small(&x, 2 + (int64_t)(rnd() % 100)); if (s62_cmp(&x, &m) >= 0) s62_small(&x, 1); break;
            default: s62_rnd_below(&x, &m); break;
            }
            tries++;
        } while (verify && !s62_iszero(&x) && !coprime(&x, &m) && tries < 1000);
        if (verify && !s62_iszero(&x) && !coprime(&x, &m)) return 0;
        if ((rnd() & 3) == 0 && x.v[1] < L62 && x.v[0] > 0) { x.v[0] -= L62 + 1; x.v[1] += 1; }
        put_s62(rec, &x);
        put_mi(rec + 40, &mi);
    } else if (strcmp(mode, "pdvar") == 0) {
        int64_t eta = rnd_eta_var(verify);
        uint64_t f0 = rnd_f_var();
        put64(rec, (uint64_t)eta);
        put64(rec + 8, f0);
        put64(rec + 16, rnd_g_var(f0));
        put64(rec + 24, (uint64_t)rnd_jac());
    } else if (strcmp(mode, "jacobi") == 0) {
        secp256k1_modinv64_modinfo mi;
        s62 m, x, k;
        int tries = 0;
        do {
            gen_modulus(&mi, (int)(rnd() % 10));
            canon_modulus(&m, &mi);
            switch (rnd() % 10) {
            case 0: s62_small(&x, verify ? 1 : 0); break;
            case 1: s62_small(&x, 1); break;
            case 2: s62_small(&k, 1); s62_sub(&x, &m, &k); break;
            case 3: s62_small(&k, 2); s62_sub(&x, &m, &k); break;
            case 4: s62_small(&x, 2 + (int64_t)(rnd() % 100)); if (s62_cmp(&x, &m) >= 0) s62_small(&x, 1); break;
            case 5: if (!verify) { x = m; break; } s62_rnd_below(&x, &m); break;
            default: s62_rnd_below(&x, &m); break;
            }
            tries++;
        } while (verify && (s62_iszero(&x) || !coprime(&x, &m)) && tries < 1000);
        if (verify && (s62_iszero(&x) || !coprime(&x, &m))) return 0;
        if (!verify && (rnd() & 7) == 0 && x.v[1] < L62 && x.v[0] > 0) { x.v[0] -= L62 + 1; x.v[1] += 1; }
        put_s62(rec, &x);
        put_mi(rec + 40, &mi);
    } else {
        secp256k1_modinv64_modinfo mi;
        s62 m, x, k;
        int tries = 0;
        do {
            gen_modulus(&mi, (int)(rnd() % 8));
            canon_modulus(&m, &mi);
            switch (rnd() % 8) {
            case 0: s62_small(&x, 0); break;
            case 1: s62_small(&x, 1); break;
            case 2: s62_small(&k, 1); s62_sub(&x, &m, &k); break;
            case 3: s62_small(&k, 2); s62_sub(&x, &m, &k); break;
            default: s62_rnd_below(&x, &m); break;
            }
            tries++;
        } while (verify && !s62_iszero(&x) && !coprime(&x, &m) && tries < 1000);
        if (verify && !s62_iszero(&x) && !coprime(&x, &m)) return 0;
        put_s62(rec, &x);
        put_mi(rec + 40, &mi);
    }
    return 1;
}

static void mi_run(const char *mode, const unsigned char *rec, unsigned char *res) {
    if (strcmp(mode, "divsteps") == 0) {
        secp256k1_modinv64_trans2x2 t;
        int64_t z = secp256k1_modinv64_divsteps_59((int64_t)get64(rec), get64(rec + 8), get64(rec + 16), &t);
        put64(res + 8, (uint64_t)z);
        put_trans(res + 16, &t);
        return;
    }
    if (strcmp(mode, "fg") == 0) {
        s62 f, g;
        secp256k1_modinv64_trans2x2 t;
        get_s62(&f, rec);
        get_s62(&g, rec + 40);
        get_trans(&t, rec + 80);
        secp256k1_modinv64_update_fg_62(&f, &g, &t);
        put_s62(res + 8, &f);
        put_s62(res + 48, &g);
    } else if (strcmp(mode, "de") == 0) {
        s62 d, e;
        secp256k1_modinv64_trans2x2 t;
        secp256k1_modinv64_modinfo mi;
        get_s62(&d, rec);
        get_s62(&e, rec + 40);
        get_trans(&t, rec + 80);
        get_mi(&mi, rec + 112);
        secp256k1_modinv64_update_de_62(&d, &e, &t, &mi);
        put_s62(res + 8, &d);
        put_s62(res + 48, &e);
    } else if (strcmp(mode, "norm") == 0) {
        s62 r;
        secp256k1_modinv64_modinfo mi;
        get_s62(&r, rec);
        get_mi(&mi, rec + 48);
        secp256k1_modinv64_normalize_62(&r, (int64_t)get64(rec + 40), &mi);
        put_s62(res + 8, &r);
    } else if (strcmp(mode, "dvar") == 0) {
        secp256k1_modinv64_trans2x2 t;
        int64_t eta = secp256k1_modinv64_divsteps_62_var((int64_t)get64(rec), get64(rec + 8), get64(rec + 16), &t);
        put64(res + 8, (uint64_t)eta);
        put_trans(res + 16, &t);
    } else if (strcmp(mode, "fgvar") == 0) {
        s62 f, g;
        secp256k1_modinv64_trans2x2 t;
        get_s62(&f, rec + 8);
        get_s62(&g, rec + 48);
        get_trans(&t, rec + 88);
        secp256k1_modinv64_update_fg_62_var((int)(int64_t)get64(rec), &f, &g, &t);
        put_s62(res + 8, &f);
        put_s62(res + 48, &g);
    } else if (strcmp(mode, "invvar") == 0) {
        s62 x;
        secp256k1_modinv64_modinfo mi;
        get_s62(&x, rec);
        get_mi(&mi, rec + 40);
        secp256k1_modinv64_var(&x, &mi);
        put_s62(res + 8, &x);
    } else if (strcmp(mode, "pdvar") == 0) {
        secp256k1_modinv64_trans2x2 t;
        int jac = (int)(int64_t)get64(rec + 24);
        int64_t eta = secp256k1_modinv64_posdivsteps_62_var((int64_t)get64(rec), get64(rec + 8), get64(rec + 16), &t, &jac);
        put64(res + 8, (uint64_t)eta);
        put_trans(res + 16, &t);
        put64(res + 48, (uint64_t)(uint32_t)jac);
    } else if (strcmp(mode, "jacobi") == 0) {
        s62 x;
        secp256k1_modinv64_modinfo mi;
        get_s62(&x, rec);
        get_mi(&mi, rec + 40);
        put64(res + 8, (uint64_t)(int64_t)secp256k1_jacobi64_maybe_var(&x, &mi));
    } else {
        s62 x;
        secp256k1_modinv64_modinfo mi;
        get_s62(&x, rec);
        get_mi(&mi, rec + 40);
        secp256k1_modinv64(&x, &mi);
        put_s62(res + 8, &x);
    }
}

static const struct secp_sub modinv_subs[] = {
    {"divsteps", 24, 40}, {"fg", 112, 80}, {"de", 160, 80}, {"norm", 96, 40}, {"inv", 88, 40},
    {"dvar", 24, 40}, {"fgvar", 120, 80}, {"invvar", 88, 40}, {"pdvar", 32, 48}, {"jacobi", 88, 8}};

static void modinv_init(void) {}

static int modinv_gen(int sub, unsigned char *rec) {
    int verify = fin_u8(secp_f) & 1;
    return mi_gen(modinv_subs[sub].name, rec, verify);
}

static void modinv_run(int sub, const unsigned char *rec, unsigned char *out) {
    unsigned char res[96];
    memset(res, 0, sizeof(res));
    mi_run(modinv_subs[sub].name, rec, res);
    memcpy(out, res + 8, modinv_subs[sub].out);
}

SECP_AREA_DEFINE(modinv, modinv_subs, modinv_init, modinv_gen, modinv_run)
