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

static const uint64_t NL[4] = {0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL};

static void gen_scalar(unsigned char *p, int verify) {
    uint64_t d[4];
    int i;
    uint64_t sel = rnd() % 8;
    for (i = 0; i < 4; ++i) d[i] = rnd();
    switch (sel) {
    case 0: for (i = 0; i < 4; ++i) d[i] = 0; break;
    case 1: d[0] = 1 + rnd() % 5; d[1] = d[2] = d[3] = 0; break;
    case 2: for (i = 0; i < 4; ++i) d[i] = NL[i]; d[0] -= 1 + rnd() % 3; break;
    case 3: if (!verify) { for (i = 0; i < 4; ++i) d[i] = NL[i]; d[0] += rnd() % 3; } break;
    case 4: if (!verify) { for (i = 0; i < 4; ++i) d[i] = UINT64_MAX; } break;
    default: break;
    }
    if (verify) {
        for (;;) {
            int ge = 1;
            for (i = 3; i >= 0; --i) {
                if (d[i] > NL[i]) break;
                if (d[i] < NL[i]) { ge = 0; break; }
            }
            if (!ge) break;
            for (i = 0; i < 4; ++i) d[i] = rnd();
        }
    }
    for (i = 0; i < 4; ++i) put64(p + 8 * i, d[i]);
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

static const unsigned char NB[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41};

static const uint64_t NHL[4] = {0xDFE92F46681B20A0ULL, 0x5D576E7357A4501DULL, 0xFFFFFFFFFFFFFFFFULL, 0x7FFFFFFFFFFFFFFFULL};

static int u256_lt_n(const uint64_t d[4]) {
    int i;
    for (i = 3; i >= 0; --i) {
        if (d[i] < NL[i]) return 1;
        if (d[i] > NL[i]) return 0;
    }
    return 0;
}

static void gen_b32n(unsigned char *p) {
    int i;
    uint64_t sel = rnd() % 10;
    for (i = 0; i < 32; ++i) p[i] = (unsigned char)rnd();
    if (sel <= 2) {
        int d = (int)(rnd() % 5) - 2;
        memcpy(p, NB, 32);
        if (d < 0) {
            int borrow = -d;
            for (i = 31; i >= 0 && borrow; --i) { int v = p[i] - borrow; p[i] = (unsigned char)v; borrow = v < 0; }
        } else {
            int carry = d;
            for (i = 31; i >= 0 && carry; --i) { int v = p[i] + carry; p[i] = (unsigned char)v; carry = v >> 8; }
        }
    } else if (sel == 3) {
        memset(p, (rnd() & 1) ? 0xFF : 0, 32);
    } else if (sel == 4) {
        memset(p, 0, 32);
        p[31] = (unsigned char)(rnd() % 3);
    } else if (sel == 5) {
        memset(p, 0xFF, 32);
        p[31 - (int)(rnd() % 32)] = (unsigned char)rnd();
    }
}

static void gen_scalar_x(uint64_t d[4], int verify) {
    unsigned char b[32];
    int i;
    uint64_t sel = rnd() % 10;
    if (sel < 8) {
        gen_scalar(b, verify);
        for (i = 0; i < 4; ++i) d[i] = get64(b + 8 * i);
    } else if (sel == 8) {
        for (i = 0; i < 4; ++i) d[i] = NHL[i];
        d[0] += rnd() % 3;
        d[0] -= 1;
    } else {
        for (i = 0; i < 4; ++i) d[i] = 0;
        d[rnd() % 2] = rnd();
        if (rnd() & 1) d[0] = 1;
    }
    if (verify) {
        while (!u256_lt_n(d)) for (i = 0; i < 4; ++i) d[i] = rnd();
    }
}

static void put_sc(unsigned char *p, const uint64_t d[4]) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, d[i]);
}

static void get_scalar(secp256k1_scalar *s, const unsigned char *p) {
    int i;
    for (i = 0; i < 4; ++i) s->d[i] = get64(p + 8 * i);
}

static void put_scalar(unsigned char *p, const secp256k1_scalar *s) {
    int i;
    for (i = 0; i < 4; ++i) put64(p + 8 * i, s->d[i]);
}

static int ext_gen(const char *mode, unsigned char *rec, int verify) {
    uint64_t d[4], e[4];
    int i;
    if (strcmp(mode, "sinv") == 0 || strcmp(mode, "sinvvar") == 0) {
        gen_scalar(rec, verify);
    } else if (strcmp(mode, "ssetb32") == 0 || strcmp(mode, "sseckey") == 0) {
        gen_b32n(rec);
    } else if (strcmp(mode, "sgetb32") == 0 || strcmp(mode, "sneg") == 0 || strcmp(mode, "shigh") == 0 ||
               strcmp(mode, "s128") == 0 || strcmp(mode, "slambda") == 0) {
        gen_scalar_x(d, verify);
        put_sc(rec, d);
    } else if (strcmp(mode, "ssetint") == 0) {
        uint64_t v = (rnd() & 1) ? (rnd() & 0xFFFFFFFFULL) : (rnd() % 3);
        if ((rnd() % 4) == 0) v = 0xFFFFFFFFULL;
        put64(rec, v);
    } else if (strcmp(mode, "sadd") == 0 || strcmp(mode, "smul") == 0 || strcmp(mode, "seq") == 0 ||
               strcmp(mode, "sshift") == 0) {
        gen_scalar_x(d, verify);
        gen_scalar_x(e, verify);
        if ((rnd() % 5) == 0) for (i = 0; i < 4; ++i) e[i] = d[i];
        put_sc(rec, d);
        put_sc(rec + 32, e);
        if (mode[1] == 's') {
            uint64_t s;
            static const uint64_t shs[] = {256, 257, 319, 320, 321, 383, 384, 385, 447, 448, 449, 511, 512};
            if (rnd() & 1) s = shs[rnd() % (sizeof(shs) / sizeof(shs[0]))];
            else if (verify) s = 256 + rnd() % 257;
            else s = 1 + rnd() % 512;
            put64(rec + 64, s);
        }
    } else if (strcmp(mode, "scadd") == 0) {
        uint64_t bit;
        int64_t f;
        for (;;) {
            gen_scalar_x(d, verify);
            bit = rnd() % 256;
            f = (int64_t)(rnd() & 1);
            if (!verify) {
                if ((rnd() % 4) == 0) bit = rnd() & 0xFFFFFFFFULL;
                if ((rnd() % 4) == 0) f = gen_int_any(0);
                break;
            }
            if (f) {
                uint64_t t[4], c = 0;
                for (i = 0; i < 4; ++i) {
                    uint64_t add = ((uint64_t)(bit >> 6) == (uint64_t)i) ? ((uint64_t)1 << (bit & 63)) : 0;
                    uint64_t s1 = d[i] + add;
                    uint64_t c1 = s1 < add;
                    uint64_t s2 = s1 + c;
                    c = c1 | (s2 < c);
                    t[i] = s2;
                }
                if (c || !u256_lt_n(t)) continue;
            }
            break;
        }
        put_sc(rec, d);
        put64(rec + 32, bit);
        put64(rec + 40, (uint64_t)f);
    } else if (strcmp(mode, "scneg") == 0) {
        int64_t f;
        gen_scalar_x(d, verify);
        f = (int64_t)(rnd() & 1);
        if (!verify && (rnd() % 4) == 0) { f = gen_int_any(0); if (f == INT32_MIN) f = 0; }
        put_sc(rec, d);
        put64(rec + 32, (uint64_t)f);
    } else if (strcmp(mode, "sbits") == 0 || strcmp(mode, "sbitsv") == 0) {
        uint64_t off, cnt;
        gen_scalar_x(d, verify);
        for (;;) {
            cnt = 1 + rnd() % 32;
            if ((rnd() % 4) == 0) cnt = (rnd() & 1) ? 32 : 1;
            off = rnd() % 256;
            if ((rnd() % 4) == 0) off = 256 - cnt;
            if (mode[5] == 'v') {
                if (off + cnt > 256) continue;
            } else if (verify) {
                if (off + cnt > 256 || ((off + cnt - 1) >> 5) != (off >> 5)) continue;
            }
            break;
        }
        put_sc(rec, d);
        put64(rec + 32, off);
        put64(rec + 40, cnt);
    } else {
        return 0;
    }
    return 1;
}

static int ext_run(const char *mode, const unsigned char *rec, unsigned char *res) {
    secp256k1_scalar x, y, z;
    if (strcmp(mode, "sinv") == 0 || strcmp(mode, "sinvvar") == 0) {
        get_scalar(&x, rec);
        if (strcmp(mode, "sinv") == 0) secp256k1_scalar_inverse(&y, &x);
        else secp256k1_scalar_inverse_var(&y, &x);
        put_scalar(res + 8, &y);
    } else if (strcmp(mode, "ssetb32") == 0) {
        int over = 7;
        secp256k1_scalar_set_b32(&x, rec, &over);
        put_scalar(res + 8, &x);
        put64(res + 40, (uint64_t)(int64_t)over);
    } else if (strcmp(mode, "sseckey") == 0) {
        int ok = secp256k1_scalar_set_b32_seckey(&x, rec);
        put_scalar(res + 8, &x);
        put64(res + 40, (uint64_t)(int64_t)ok);
    } else if (strcmp(mode, "sgetb32") == 0) {
        get_scalar(&x, rec);
        secp256k1_scalar_get_b32(res + 8, &x);
    } else if (strcmp(mode, "ssetint") == 0) {
        secp256k1_scalar_set_int(&x, (unsigned int)get64(rec));
        put_scalar(res + 8, &x);
    } else if (strcmp(mode, "sadd") == 0) {
        int o;
        get_scalar(&x, rec);
        get_scalar(&y, rec + 32);
        o = secp256k1_scalar_add(&z, &x, &y);
        put_scalar(res + 8, &z);
        put64(res + 40, (uint64_t)(int64_t)o);
    } else if (strcmp(mode, "scadd") == 0) {
        get_scalar(&x, rec);
        secp256k1_scalar_cadd_bit(&x, (unsigned int)get64(rec + 32), (int)(int64_t)get64(rec + 40));
        put_scalar(res + 8, &x);
    } else if (strcmp(mode, "sneg") == 0) {
        get_scalar(&x, rec);
        secp256k1_scalar_negate(&y, &x);
        put_scalar(res + 8, &y);
    } else if (strcmp(mode, "scneg") == 0) {
        int o;
        get_scalar(&x, rec);
        o = secp256k1_scalar_cond_negate(&x, (int)(int64_t)get64(rec + 32));
        put_scalar(res + 8, &x);
        put64(res + 40, (uint64_t)(int64_t)o);
    } else if (strcmp(mode, "smul") == 0) {
        get_scalar(&x, rec);
        get_scalar(&y, rec + 32);
        secp256k1_scalar_mul(&z, &x, &y);
        put_scalar(res + 8, &z);
    } else if (strcmp(mode, "sbits") == 0) {
        get_scalar(&x, rec);
        put64(res + 8, (uint64_t)secp256k1_scalar_get_bits_limb32(&x, (unsigned int)get64(rec + 32), (unsigned int)get64(rec + 40)));
    } else if (strcmp(mode, "sbitsv") == 0) {
        get_scalar(&x, rec);
        put64(res + 8, (uint64_t)secp256k1_scalar_get_bits_var(&x, (unsigned int)get64(rec + 32), (unsigned int)get64(rec + 40)));
    } else if (strcmp(mode, "shigh") == 0) {
        get_scalar(&x, rec);
        put64(res + 8, (uint64_t)(int64_t)secp256k1_scalar_is_high(&x));
    } else if (strcmp(mode, "seq") == 0) {
        get_scalar(&x, rec);
        get_scalar(&y, rec + 32);
        put64(res + 8, (uint64_t)(int64_t)secp256k1_scalar_eq(&x, &y));
    } else if (strcmp(mode, "sshift") == 0) {
        get_scalar(&x, rec);
        get_scalar(&y, rec + 32);
        secp256k1_scalar_mul_shift_var(&z, &x, &y, (unsigned int)get64(rec + 64));
        put_scalar(res + 8, &z);
    } else if (strcmp(mode, "s128") == 0) {
        get_scalar(&x, rec);
        secp256k1_scalar_split_128(&y, &z, &x);
        put_scalar(res + 8, &y);
        put_scalar(res + 40, &z);
    } else if (strcmp(mode, "slambda") == 0) {
        get_scalar(&x, rec);
        secp256k1_scalar_split_lambda(&y, &z, &x);
        put_scalar(res + 8, &y);
        put_scalar(res + 40, &z);
    } else {
        return 0;
    }
    return 1;
}


static void neg_sc(uint64_t d[4]) {
    secp256k1_scalar x;
    int i;
    for (i = 0; i < 4; ++i) x.d[i] = d[i];
    secp256k1_scalar_negate(&x, &x);
    for (i = 0; i < 4; ++i) d[i] = x.d[i];
}

static void gen_fit128(uint64_t d[4]) {
    static const uint64_t edge[][2] = {
        {0, 0}, {1, 0}, {2, 0}, {3, 0}, {UINT64_MAX, 0}, {0, 1}, {0, (uint64_t)1 << 63},
        {UINT64_MAX, UINT64_MAX}, {UINT64_MAX - 1, UINT64_MAX}, {1, (uint64_t)1 << 63}, {UINT64_MAX, UINT64_MAX >> 1}
    };
    secp256k1_scalar k, r1, r2;
    uint64_t kd[4];
    int i;
    uint64_t sel = rnd() % 8;
    d[2] = d[3] = 0;
    if (sel < 3) {
        gen_scalar_x(kd, 1);
        for (i = 0; i < 4; ++i) k.d[i] = kd[i];
        secp256k1_scalar_split_lambda(&r1, &r2, &k);
        if (rnd() & 1) r1 = r2;
        for (i = 0; i < 4; ++i) d[i] = r1.d[i];
        return;
    } else if (sel < 5) {
        gen_scalar_x(kd, 1);
        for (i = 0; i < 4; ++i) k.d[i] = kd[i];
        secp256k1_scalar_split_128(&r1, &r2, &k);
        if (rnd() & 1) r1 = r2;
        for (i = 0; i < 4; ++i) d[i] = r1.d[i];
        return;
    } else if (sel < 7) {
        d[0] = rnd();
        d[1] = rnd() >> (rnd() % 64);
    } else {
        uint64_t e = rnd() % (sizeof(edge) / sizeof(edge[0]));
        d[0] = edge[e][0];
        d[1] = edge[e][1];
    }
    if (rnd() & 1) neg_sc(d);
}

static void wnaf_gen(const char *mode, unsigned char *rec, int verify) {
    uint64_t d[4];
    uint64_t w = (mode[4] == 's' || (rnd() & 1)) ? 5 : 15;
    if (verify || (rnd() % 3) == 0) gen_fit128(d);
    else gen_scalar_x(d, 0);
    put_sc(rec, d);
    put64(rec + 32, w);
    put64(rec + 40, 129);
}

static void wnaf_run(const char *mode, const unsigned char *rec, unsigned char *res) {
    secp256k1_scalar x;
    int w = (int)get64(rec + 32), len = (int)get64(rec + 40), ret, i;
    get_scalar(&x, rec);
    if (mode[4] == 's') {
        int8_t a[256];
        memset(a, 0x5A, sizeof(a));
        ret = secp256k1_ecmult_wnaf_small(a, len, &x, w);
        for (i = 0; i < 256; ++i) {
            uint32_t v = (uint32_t)(int32_t)a[i];
            res[16 + 4 * i] = (unsigned char)v;
            res[17 + 4 * i] = (unsigned char)(v >> 8);
            res[18 + 4 * i] = (unsigned char)(v >> 16);
            res[19 + 4 * i] = (unsigned char)(v >> 24);
        }
    } else {
        int a[256];
        for (i = 0; i < 256; ++i) a[i] = 0x5A5A5A5A;
        ret = secp256k1_ecmult_wnaf(a, len, &x, w);
        for (i = 0; i < 256; ++i) {
            uint32_t v = (uint32_t)a[i];
            res[16 + 4 * i] = (unsigned char)v;
            res[17 + 4 * i] = (unsigned char)(v >> 8);
            res[18 + 4 * i] = (unsigned char)(v >> 16);
            res[19 + 4 * i] = (unsigned char)(v >> 24);
        }
    }
    put64(res + 8, (uint64_t)(int64_t)ret);
}

static const struct secp_sub scalar_subs[] = {
    {"ssetb32", 32, 40}, {"sseckey", 32, 40}, {"sgetb32", 32, 32}, {"ssetint", 8, 32}, {"sadd", 64, 40},
    {"scadd", 48, 32}, {"sneg", 32, 32}, {"scneg", 40, 40}, {"smul", 64, 32}, {"sbits", 48, 8},
    {"sbitsv", 48, 8}, {"shigh", 32, 8}, {"seq", 64, 8}, {"sshift", 72, 32}, {"s128", 32, 64},
    {"slambda", 32, 64}, {"sinv", 32, 32}, {"sinvvar", 32, 32}, {"wnaf", 48, 1032}, {"wnafs", 48, 1032}};

static void scalar_init(void) {}

static int scalar_gen(int sub, unsigned char *rec) {
    const char *mode = scalar_subs[sub].name;
    int verify = fin_u8(secp_f) & 1;
    if (mode[0] == 'w') wnaf_gen(mode, rec, verify);
    else ext_gen(mode, rec, verify);
    return 1;
}

static void scalar_run(int sub, const unsigned char *rec, unsigned char *out) {
    const char *mode = scalar_subs[sub].name;
    unsigned char res[1040];
    memset(res, 0, sizeof(res));
    if (mode[0] == 'w') wnaf_run(mode, rec, res);
    else ext_run(mode, rec, res);
    memcpy(out, res + 8, scalar_subs[sub].out);
}

SECP_AREA_DEFINE(scalar, scalar_subs, scalar_init, scalar_gen, scalar_run)
