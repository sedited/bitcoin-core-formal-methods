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

static void put_sc(unsigned char *p, const uint64_t d[4]) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, d[i]);
}

static int canon_ge_p(const uint64_t n[5]) {
    int i;
    for (i = 4; i >= 0; --i) {
        if (n[i] > PL[i]) return 1;
        if (n[i] < PL[i]) return 0;
    }
    return 1;
}

static uint64_t rnd_bits(int b) {
    return b >= 64 ? rnd() : (rnd() & (((uint64_t)1 << b) - 1));
}

static void gen_normalized(rfe *a) {
    int i;
    uint64_t sel = rnd() % 10;
    for (i = 0; i < 5; ++i) a->n[i] = 0;
    switch (sel) {
    case 0: break;
    case 1: a->n[0] = 1 + rnd() % 3; break;
    case 2: for (i = 0; i < 5; ++i) a->n[i] = PL[i]; a->n[0] -= 1 + rnd() % 3; break;
    case 3: for (i = 1; i < 5; ++i) a->n[i] = PL[i]; a->n[0] = rnd_bits(52) % PL[0]; break;
    case 4: for (i = 0; i < 4; ++i) a->n[i] = (rnd() & 1) ? 0xFFFFFFFFFFFFFULL : 0; a->n[4] = (rnd() & 1) ? 0xFFFFFFFFFFFFULL : 0; if (canon_ge_p(a->n)) a->n[0] = 0; break;
    default:
        do {
            for (i = 0; i < 4; ++i) a->n[i] = rnd_bits(52);
            a->n[4] = rnd_bits(48);
            if (rnd() & 1) a->n[(int)(rnd() % 5)] = 0;
        } while (canon_ge_p(a->n));
        break;
    }
    a->norm = 1;
    a->mag = ((a->n[0] | a->n[1] | a->n[2] | a->n[3] | a->n[4]) == 0 && (rnd() & 1)) ? 0 : 1;
}

static void gen_mag(rfe *a, int m) {
    int i;
    uint64_t b[5];
    uint64_t sel = rnd() % 12;
    for (i = 0; i < 4; ++i) b[i] = 2 * (uint64_t)m * 0xFFFFFFFFFFFFFULL;
    b[4] = 2 * (uint64_t)m * 0x0FFFFFFFFFFFFULL;
    a->norm = 0;
    a->mag = m;
    if (m == 0) {
        for (i = 0; i < 5; ++i) a->n[i] = 0;
        return;
    }
    for (i = 0; i < 5; ++i) {
        switch (sel) {
        case 0: a->n[i] = b[i]; break;
        case 1: a->n[i] = PL[i]; break;
        case 2: a->n[i] = 2 * PL[i] - (i == 0); break;
        case 3: a->n[i] = PL[i] - (i == 0); break;
        case 4: a->n[i] = b[i] - (rnd() % 3); break;
        case 5: a->n[i] = (rnd() & 1) ? b[i] : 0; break;
        case 6: a->n[i] = 2 * PL[i]; break;
        case 7: a->n[i] = PL[i] * (uint64_t)(1 + rnd() % (2 * (uint64_t)m)); break;
        default: a->n[i] = rnd() % (b[i] + 1); break;
        }
        if (a->n[i] > b[i]) a->n[i] = b[i];
    }
}

static void gen_valid(rfe *a, int maxm) {
    uint64_t sel = rnd() % 8;
    int m;
    if (maxm >= 1 && sel == 0) { gen_normalized(a); return; }
    if (sel == 1 || sel == 2) m = maxm;
    else if (sel == 3) m = maxm >= 1 ? 1 : 0;
    else m = (int)(rnd() % (uint64_t)(maxm + 1));
    gen_mag(a, m);
}

static void gen_any(rfe *a) {
    int i;
    uint64_t sel = rnd() % 8;
    if (sel >= 6) {
        for (i = 0; i < 5; ++i) a->n[i] = PL[i];
        if (sel == 7) a->n[0] += rnd() % 3;
        else a->n[(int)(rnd() % 5)] -= rnd() & 1;
        a->mag = 0;
        a->norm = 0;
        return;
    }
    for (i = 0; i < 5; ++i) {
        switch (sel) {
        case 0: a->n[i] = rnd(); break;
        case 1: a->n[i] = rnd_bits(i == 4 ? 52 : 56); break;
        case 2: a->n[i] = (rnd() & 1) ? UINT64_MAX : 0; break;
        case 3: a->n[i] = rnd_bits((int)(rnd() % 65)); break;
        default: a->n[i] = rnd_bits(i == 4 ? 49 : 53); break;
        }
    }
    a->mag = 0;
    a->norm = 0;
}

static void gen_b32(unsigned char *p) {
    static const unsigned char pb[32] = {
        0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
        0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE, 0xFF, 0xFF, 0xFC, 0x2F};
    int i;
    uint64_t sel = rnd() % 8;
    for (i = 0; i < 32; ++i) p[i] = (unsigned char)rnd();
    if (sel == 0) {
        int d = (int)(rnd() % 5) - 2;
        memcpy(p, pb, 32);
        if (d < 0) {
            p[31] = (unsigned char)(p[31] + d);
        } else {
            int carry = d;
            for (i = 31; i >= 0 && carry; --i) { int v = p[i] + carry; p[i] = (unsigned char)v; carry = v >> 8; }
        }
    } else if (sel == 1) {
        memset(p, (rnd() & 1) ? 0xFF : 0, 32);
    } else if (sel == 2) {
        memset(p, 0xFF, 32);
        p[31 - (int)(rnd() % 32)] = (unsigned char)rnd();
    }
}

static int64_t gen_int_any(int no_max) {
    int64_t v;
    switch (rnd() % 4) {
    case 0: v = (int64_t)(rnd() % 70) - 5; break;
    case 1: v = (rnd() & 1) ? INT32_MIN : INT32_MAX; break;
    default: v = (int64_t)(int32_t)(uint32_t)rnd(); break;
    }
    if (no_max && v == INT32_MAX) v = INT32_MAX - 1;
    return v;
}

static void gen_square_rfe(rfe *a, int neg) {
    secp256k1_fe x, y;
    rfe t;
    int i;
    gen_normalized(&t);
    for (i = 0; i < 5; ++i) x.n[i] = t.n[i];
#ifdef VERIFY
    x.magnitude = 1;
    x.normalized = 1;
#endif
    secp256k1_fe_sqr(&y, &x);
    if (neg) {
        secp256k1_fe z;
        secp256k1_fe_negate(&z, &y, 1);
        y = z;
    }
    secp256k1_fe_normalize(&y);
    for (i = 0; i < 5; ++i) a->n[i] = y.n[i];
    a->mag = 1;
    a->norm = (rnd() & 1);
}

static int ext_gen(const char *mode, unsigned char *rec, int verify) {
    rfe a, b;
    uint64_t d[4], e[4];
    int i;
    if (strcmp(mode, "fsqrt") == 0 || strcmp(mode, "fissq") == 0) {
        uint64_t sel = rnd() % 4;
        if (sel == 0) gen_square_rfe(&a, 0);
        else if (sel == 1) gen_square_rfe(&a, 1);
        else if (verify) gen_valid(&a, mode[1] == 's' ? 8 : 32);
        else gen_any(&a);
        put_rfe(rec, &a);
    } else if (strcmp(mode, "fequal") == 0) {
        if (verify) {
            gen_valid(&a, 1);
            gen_valid(&b, 30);
        } else {
            gen_any(&a);
            gen_any(&b);
        }
        switch (rnd() % 4) {
        case 0: b = a; break;
        case 1:
            if (!verify || a.mag <= 29) {
                for (i = 0; i < 5; ++i) b.n[i] = a.n[i] + 2 * PL[i];
                b.mag = a.mag + 1;
                b.norm = 0;
            }
            break;
        default: break;
        }
        put_rfe(rec, &a);
        put_rfe(rec + 56, &b);
    } else if (strcmp(mode, "fcmov") == 0) {
        int64_t f;
        if (verify) {
            gen_valid(&a, 32);
            gen_valid(&b, 32);
            f = (int64_t)(rnd() & 1);
        } else {
            gen_any(&a);
            gen_any(&b);
            f = (rnd() & 1) ? (int64_t)(rnd() & 1) : gen_int_any(0);
        }
        put_rfe(rec, &a);
        put_rfe(rec + 56, &b);
        put64(rec + 112, (uint64_t)f);
    } else if (strcmp(mode, "fstor") == 0 || strcmp(mode, "fiszero") == 0 || strcmp(mode, "fisodd") == 0) {
        if (verify) gen_normalized(&a); else gen_any(&a);
        put_rfe(rec, &a);
    } else if (strcmp(mode, "fcmp") == 0) {
        if (verify) { gen_normalized(&a); gen_normalized(&b); } else { gen_any(&a); gen_any(&b); }
        if ((rnd() % 4) == 0) b = a;
        else if ((rnd() % 3) == 0) { b = a; b.n[(int)(rnd() % 5)] ^= 1; if (verify && canon_ge_p(b.n)) b = a; }
        put_rfe(rec, &a);
        put_rfe(rec + 56, &b);
    } else if (strcmp(mode, "ffromstor") == 0) {
        for (;;) {
            uint64_t sel = rnd() % 6;
            for (i = 0; i < 4; ++i) d[i] = rnd();
            if (sel == 0) { d[0] = 0xFFFFFFFEFFFFFC2FULL - 1 + rnd() % 3; d[1] = d[2] = d[3] = UINT64_MAX; }
            else if (sel == 1) { for (i = 0; i < 4; ++i) d[i] = (rnd() & 1) ? UINT64_MAX : 0; }
            if (!verify) break;
            if (!(d[3] == UINT64_MAX && d[2] == UINT64_MAX && d[1] == UINT64_MAX && d[0] >= 0xFFFFFFFEFFFFFC2FULL)) break;
        }
        put_sc(rec, d);
    } else if (strcmp(mode, "fscmov") == 0) {
        int64_t f = verify ? (int64_t)(rnd() & 1) : ((rnd() & 1) ? (int64_t)(rnd() & 1) : gen_int_any(0));
        for (i = 0; i < 4; ++i) { d[i] = rnd(); e[i] = rnd(); }
        put_sc(rec, d);
        put_sc(rec + 32, e);
        put64(rec + 64, (uint64_t)f);
    } else if (strcmp(mode, "fsetint") == 0) {
        int64_t v;
        switch (rnd() % 4) {
        case 0: v = 0; break;
        case 1: v = (rnd() & 1) ? 0x7FFF : 1; break;
        default: v = (int64_t)(rnd() % 0x8000); break;
        }
        if (!verify && (rnd() & 1)) v = gen_int_any(0);
        put64(rec, (uint64_t)v);
    } else {
        return 0;
    }
    return 1;
}

static int ext_run(const char *mode, const unsigned char *rec, unsigned char *res) {
    secp256k1_fe a, b, r;
    secp256k1_fe_storage sa, sb;
    int i;
    if (strcmp(mode, "fsqrt") == 0) {
        int ret;
        get_fe(&a, rec);
        ret = secp256k1_fe_sqrt(&r, &a);
        put_fe(res + 8, &r);
        put64(res + 64, (uint64_t)ret);
    } else if (strcmp(mode, "fissq") == 0) {
        get_fe(&a, rec);
        put64(res + 8, (uint64_t)secp256k1_fe_is_square_var(&a));
    } else if (strcmp(mode, "fequal") == 0) {
        get_fe(&a, rec);
        get_fe(&b, rec + 56);
        put64(res + 8, (uint64_t)secp256k1_fe_equal(&a, &b));
    } else if (strcmp(mode, "fcmov") == 0) {
        get_fe(&r, rec);
        get_fe(&a, rec + 56);
        secp256k1_fe_cmov(&r, &a, (int)(int64_t)get64(rec + 112));
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fstor") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_to_storage(&sa, &a);
        for (i = 0; i < 4; ++i) put64(res + 8 + 8 * i, sa.n[i]);
    } else if (strcmp(mode, "ffromstor") == 0) {
        for (i = 0; i < 4; ++i) sa.n[i] = get64(rec + 8 * i);
        secp256k1_fe_from_storage(&r, &sa);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fscmov") == 0) {
        for (i = 0; i < 4; ++i) { sa.n[i] = get64(rec + 8 * i); sb.n[i] = get64(rec + 32 + 8 * i); }
        secp256k1_fe_storage_cmov(&sa, &sb, (int)(int64_t)get64(rec + 64));
        for (i = 0; i < 4; ++i) put64(res + 8 + 8 * i, sa.n[i]);
    } else if (strcmp(mode, "fsetint") == 0) {
        secp256k1_fe_set_int_unchecked(&r, (int)(int64_t)get64(rec));
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fiszero") == 0) {
        get_fe(&a, rec);
        put64(res + 8, (uint64_t)secp256k1_fe_is_zero(&a));
    } else if (strcmp(mode, "fisodd") == 0) {
        get_fe(&a, rec);
        put64(res + 8, (uint64_t)secp256k1_fe_is_odd(&a));
    } else if (strcmp(mode, "fcmp") == 0) {
        get_fe(&a, rec);
        get_fe(&b, rec + 56);
        put64(res + 8, (uint64_t)(int64_t)secp256k1_fe_cmp_var(&a, &b));
    } else {
        return 0;
    }
    return 1;
}

static void field_gen(const char *mode, unsigned char *rec, int verify) {
    rfe a, b;
    if (ext_gen(mode, rec, verify)) return;
    if (strcmp(mode, "fmul") == 0 || strcmp(mode, "fadd") == 0) {
        if (!verify) {
            gen_any(&a);
            gen_any(&b);
        } else if (mode[1] == 'm') {
            gen_valid(&a, 8);
            gen_valid(&b, 8);
        } else {
            gen_valid(&a, (int)(rnd() % 33));
            gen_valid(&b, 32 - (int)a.mag);
        }
        put_rfe(rec, &a);
        put_rfe(rec + 56, &b);
    } else if (strcmp(mode, "faddint") == 0 || strcmp(mode, "fneg") == 0 || strcmp(mode, "fmulint") == 0) {
        int64_t v;
        if (!verify) {
            gen_any(&a);
            v = gen_int_any(mode[1] == 'n');
        } else if (mode[1] == 'a') {
            gen_valid(&a, 31);
            switch (rnd() % 4) {
            case 0: v = 0; break;
            case 1: v = 0x7FFF; break;
            default: v = (int64_t)(rnd() % 0x8000); break;
            }
        } else if (mode[1] == 'n') {
            v = (rnd() & 1) ? 31 : (int64_t)(rnd() % 32);
            gen_valid(&a, (int)v);
        } else {
            v = (int64_t)(rnd() % 33);
            gen_valid(&a, v == 0 ? 32 : (int)(32 / v));
        }
        put_rfe(rec, &a);
        put64(rec + 56, (uint64_t)v);
    } else if (strcmp(mode, "fsetmod") == 0) {
        gen_b32(rec);
    } else if (strcmp(mode, "fsetlim") == 0) {
        if (verify) gen_valid(&a, 32); else gen_any(&a);
        put_rfe(rec, &a);
        gen_b32(rec + 56);
    } else if (strcmp(mode, "fgetb32") == 0) {
        if (verify) gen_normalized(&a); else gen_any(&a);
        put_rfe(rec, &a);
    } else {
        int maxm = (strcmp(mode, "fsqr") == 0) ? 8 : (strcmp(mode, "fhalf") == 0) ? 31 : 32;
        if (verify) gen_valid(&a, maxm); else gen_any(&a);
        put_rfe(rec, &a);
    }
}

static void field_run(const char *mode, const unsigned char *rec, unsigned char *res) {
    secp256k1_fe a, b, r;
    put64(res, 0);
    if (ext_run(mode, rec, res)) return;
    if (strcmp(mode, "fmul") == 0) {
        get_fe(&a, rec);
        get_fe(&b, rec + 56);
        secp256k1_fe_mul(&r, &a, &b);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fsqr") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_sqr(&r, &a);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fnorm") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_normalize(&r);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fnormw") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_normalize_weak(&r);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fnormv") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_normalize_var(&r);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fnz") == 0) {
        get_fe(&a, rec);
        put64(res + 8, (uint64_t)secp256k1_fe_normalizes_to_zero(&a));
    } else if (strcmp(mode, "fnzv") == 0) {
        get_fe(&a, rec);
        put64(res + 8, (uint64_t)secp256k1_fe_normalizes_to_zero_var(&a));
    } else if (strcmp(mode, "fadd") == 0) {
        get_fe(&r, rec);
        get_fe(&a, rec + 56);
        secp256k1_fe_add(&r, &a);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "faddint") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_add_int(&r, (int)(int64_t)get64(rec + 56));
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fneg") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_negate_unchecked(&r, &a, (int)(int64_t)get64(rec + 56));
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fmulint") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_mul_int_unchecked(&r, (int)(int64_t)get64(rec + 56));
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fsetmod") == 0) {
        secp256k1_fe_set_b32_mod(&r, rec);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "fsetlim") == 0) {
        int ok;
        get_fe(&r, rec);
        ok = secp256k1_fe_set_b32_limit(&r, rec + 56);
        put_fe(res + 8, &r);
        put64(res + 64, (uint64_t)ok);
    } else if (strcmp(mode, "fgetb32") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_get_b32(res + 8, &a);
    } else if (strcmp(mode, "fhalf") == 0) {
        get_fe(&r, rec);
        secp256k1_fe_half(&r);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "finv") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_inv(&r, &a);
        put_fe(res + 8, &r);
    } else if (strcmp(mode, "finvvar") == 0) {
        get_fe(&a, rec);
        secp256k1_fe_inv_var(&r, &a);
        put_fe(res + 8, &r);
    }
}

static const struct secp_sub field_subs[] = {
    {"fmul", 112, 56}, {"fsqr", 56, 56}, {"fnorm", 56, 56}, {"fnormw", 56, 56}, {"fnormv", 56, 56},
    {"fnz", 56, 8}, {"fnzv", 56, 8}, {"fadd", 112, 56}, {"faddint", 64, 56}, {"fneg", 64, 56},
    {"fmulint", 64, 56}, {"fsetmod", 32, 56}, {"fsetlim", 88, 64}, {"fgetb32", 56, 32}, {"fhalf", 56, 56},
    {"finv", 56, 56}, {"finvvar", 56, 56}, {"fsqrt", 56, 64}, {"fissq", 56, 8}, {"fequal", 112, 8},
    {"fcmov", 120, 56}, {"fstor", 56, 32}, {"ffromstor", 32, 56}, {"fscmov", 72, 32}, {"fsetint", 8, 56},
    {"fiszero", 56, 8}, {"fisodd", 56, 8}, {"fcmp", 112, 8}};

static void field_init(void) {}

static int field_gen1(int sub, unsigned char *rec) {
    int verify = fin_u8(secp_f) & 1;
    field_gen(field_subs[sub].name, rec, verify);
    return 1;
}

static void field_run1(int sub, const unsigned char *rec, unsigned char *out) {
    unsigned char res[72];
    memset(res, 0, sizeof(res));
    field_run(field_subs[sub].name, rec, res);
    memcpy(out, res + 8, field_subs[sub].out);
}

SECP_AREA_DEFINE(field, field_subs, field_init, field_gen1, field_run1)
