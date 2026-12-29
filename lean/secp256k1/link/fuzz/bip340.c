#include "area.h"

#define B340_MAXLEN 1100
#define B340_MIDLEN 600

static const struct secp_sub bip340_subs[] = {{"challenge", 72 + B340_MAXLEN, 32}, {"midstate", 112 + B340_MIDLEN, 32}};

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

static void put32(unsigned char *p, uint32_t x) {
    int i;
    for (i = 0; i < 4; ++i) p[i] = (unsigned char)(x >> (8 * i));
}

static uint32_t get32(const unsigned char *p) {
    uint32_t x = 0;
    int i;
    for (i = 0; i < 4; ++i) x |= (uint32_t)p[i] << (8 * i);
    return x;
}

static size_t u16r(void) {
    size_t lo = fin_u8(secp_f);
    return lo | ((size_t)fin_u8(secp_f) << 8);
}

static void fill(unsigned char *p, size_t n, int pat) {
    size_t i;
    for (i = 0; i < n; ++i) {
        if (pat == 0) p[i] = 0;
        else if (pat == 1) p[i] = 0xff;
        else if (pat == 2) p[i] = (unsigned char)i;
        else p[i] = fin_u8(secp_f);
    }
}

static int g_cal_bip340_drop_msg = 0;

static void bip340_init(void) { g_cal_bip340_drop_msg = secp_cal_eq("bip340_drop_msg"); }

static int mid_gen(unsigned char *r) {
    static const uint32_t tagged[8] = {
        0x9cecba11ul, 0x23925381ul, 0x11679112ul, 0xd1627e0ful,
        0x97c87550ul, 0x003cc765ul, 0x90f61164ul, 0x33e9b66aul
    };
    const uint64_t top = (uint64_t)1 << 61;
    unsigned char c = fin_u8(secp_f);
    int k = fin_u8(secp_f) % 9;
    int t = 64 * k + (int)(fin_u8(secp_f) % 9) - 4;
    uint64_t bytes;
    size_t len;
    int i;
    switch (c % 8) {
    case 0: bytes = top - 64 * (uint64_t)(k + 1); break;
    case 1: bytes = top + 64 * (uint64_t)k; break;
    case 2: bytes = (uint64_t)0 - 64 * (uint64_t)(k + 1); break;
    case 3: bytes = 64 * (uint64_t)k; break;
    case 4: bytes = rnd() & ~(uint64_t)63; break;
    case 5: bytes = rnd(); break;
    case 6: bytes = 64; break;
    default: bytes = ((uint64_t)1 << (fin_u8(secp_f) % 64)) & ~(uint64_t)63; break;
    }
    if ((c >> 3) & 1) {
        len = t < 0 ? 0 : (size_t)t;
    } else {
        len = u16r() % B340_MIDLEN;
    }
    if (((c >> 4) & 1) || c % 8 == 6) {
        for (i = 0; i < 8; ++i) put32(r + 80 + 4 * i, tagged[i]);
    } else {
        fill(r + 80, 32, 3);
    }
    fill(r + 8, 32, (c >> 5) & 3);
    fill(r + 40, 32, 3);
    fill(r + 112, len, 3);
    put64(r, len);
    put64(r + 72, bytes);
    return 1;
}

static int bip340_gen(int sub, unsigned char *r) {
    static const size_t lens[] = {0, 1, 31, 32, 55, 56, 63, 64, 65, 119, 120, 1000};
    size_t len;
    if (sub == 1) return mid_gen(r);
    if (fin_u8(secp_f) & 1) {
        unsigned char s = fin_u8(secp_f);
        unsigned char t = fin_u8(secp_f);
        len = lens[s % 12];
        fill(r + 8, 32, t & 3);
        fill(r + 40, 32, (t >> 2) & 3);
        fill(r + 72, len, (t >> 4) & 3);
    } else {
        len = u16r() % B340_MAXLEN;
        if (fin_u8(secp_f) % 4 == 0) len %= 130;
        fill(r + 8, 32, 3);
        fill(r + 40, 32, 3);
        fill(r + 72, len, 3);
    }
    put64(r, len);
    return 1;
}

static void mid_run(const unsigned char *r, unsigned char *o) {
    const secp256k1_hash_ctx *hc = &secp256k1_context_static->hash_ctx;
    secp256k1_sha256 sha;
    secp256k1_scalar e;
    uint32_t st[8];
    unsigned char buf[32];
    int i;
    memset(&sha, 0, sizeof(sha));
    for (i = 0; i < 8; ++i) st[i] = get32(r + 80 + 4 * i);
    secp256k1_sha256_initialize_midstate(&sha, get64(r + 72), st);
    secp256k1_sha256_write(hc, &sha, r + 8, 32);
    secp256k1_sha256_write(hc, &sha, r + 40, 32);
    secp256k1_sha256_write(hc, &sha, r + 112, g_cal_bip340_drop_msg ? 0 : (size_t)get64(r));
    secp256k1_sha256_finalize(hc, &sha, buf);
    secp256k1_scalar_set_b32(&e, buf, NULL);
    secp256k1_scalar_get_b32(o, &e);
}

static void bip340_run(int sub, const unsigned char *r, unsigned char *o) {
    secp256k1_scalar e;
    if (sub == 1) {
        mid_run(r, o);
        return;
    }
    secp256k1_schnorrsig_challenge(&secp256k1_context_static->hash_ctx, &e, r + 8, r + 72, g_cal_bip340_drop_msg ? 0 : (size_t)get64(r), r + 40);
    secp256k1_scalar_get_b32(o, &e);
}

SECP_AREA_DEFINE(bip340, bip340_subs, bip340_init, bip340_gen, bip340_run)
