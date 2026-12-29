#include "area.h"

#define GTAB_N ECMULT_TABLE_SIZE(WINDOW_G)
#define GTAB_CHUNK 64
#define GTAB_CHUNKS (2 * GTAB_N / GTAB_CHUNK)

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

static const struct secp_sub gtab_subs[] = {{"gtab", 8, 64 * GTAB_CHUNK}};

static void gtab_init(void) {}

static int gtab_gen(int sub, unsigned char *rec) {
    unsigned int lo = fin_u8(secp_f), hi = fin_u8(secp_f);
    (void)sub;
    put64(rec, (uint64_t)((lo | (hi << 8)) % GTAB_CHUNKS));
    return 1;
}

static void gtab_run(int sub, const unsigned char *rec, unsigned char *out) {
    size_t c = (size_t)(get64(rec) % GTAB_CHUNKS), k;
    int l;
    (void)sub;
    for (k = 0; k < GTAB_CHUNK; ++k) {
        size_t j = c * GTAB_CHUNK + k;
        const secp256k1_ge_storage *g = j >= GTAB_N ? secp256k1_pre_g_128 : secp256k1_pre_g;
        const secp256k1_ge_storage *e = &g[j % GTAB_N];
        for (l = 0; l < 4; ++l) {
            put64(out + 64 * k + 8 * l, e->x.n[l]);
            put64(out + 64 * k + 32 + 8 * l, e->y.n[l]);
        }
    }
}

SECP_AREA_DEFINE(gtab, gtab_subs, gtab_init, gtab_gen, gtab_run)
