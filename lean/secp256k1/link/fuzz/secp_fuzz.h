#ifndef SECP_FUZZ_H
#define SECP_FUZZ_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SECP_REC_MAX 8192

struct secp_fin {
    const unsigned char *p;
    size_t n;
    size_t o;
};

struct secp_sub {
    const char *name;
    size_t in;
    size_t out;
};

static inline unsigned char fin_u8(struct secp_fin *f) { return f->o < f->n ? f->p[f->o++] : 0; }

static inline uint64_t fin_u64(struct secp_fin *f) {
    uint64_t x = 0;
    int i;
    for (i = 0; i < 8; ++i) x |= (uint64_t)fin_u8(f) << (8 * i);
    return x;
}

static inline int secp_cal_eq(const char *name) {
    const char *env = getenv("CAL_MUTANT");
    if (env && strcmp(env, name) == 0) return 1;
    env = getenv("FUZZ_CAL");
    if (env && strcmp(env, name) == 0) return 1;
    return 0;
}

#define SECP_CAT_(a, b, c, d) a##b##c##d
#define SECP_CAT(a, b, c, d) SECP_CAT_(a, b, c, d)

#define SECP_AREA_API(grp, id) \
    void SECP_CAT(secp_, grp, _##id, _init)(void) __attribute__((weak)); \
    int SECP_CAT(secp_, grp, _##id, _nsubs)(void) __attribute__((weak)); \
    const struct secp_sub *SECP_CAT(secp_, grp, _##id, _subs)(void) __attribute__((weak)); \
    int SECP_CAT(secp_, grp, _##id, _gen)(int sub, struct secp_fin *f, unsigned char *rec) __attribute__((weak)); \
    int SECP_CAT(secp_, grp, _##id, _run)(int sub, const unsigned char *rec, unsigned char *out) __attribute__((weak));

__attribute__((noreturn)) void secp_real_abort(void);

#ifdef __cplusplus
}
#endif

#endif
