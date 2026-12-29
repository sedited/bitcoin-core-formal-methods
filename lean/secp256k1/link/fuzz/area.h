#ifndef SECP_AREA_H
#define SECP_AREA_H

#ifndef SECP_GRP
#error "SECP_GRP must be plain or verify"
#endif

#define abort secp_area_abort

#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "secp256k1.c"
#include "precomputed_ecmult.c"
#include "precomputed_ecmult_gen.c"

#include "secp_fuzz.h"

static jmp_buf secp_jb;
static volatile int secp_armed;
static struct secp_fin *secp_f;

void abort(void) {
    if (secp_armed) {
        secp_armed = 0;
        longjmp(secp_jb, 1);
    }
    secp_real_abort();
}

static uint64_t rnd(void) { return fin_u64(secp_f); }

#define SECP_AREA_DEFINE(id, subs, init_fn, gen_fn, run_fn) \
    void SECP_CAT(secp_, SECP_GRP, _##id, _init)(void) { init_fn(); } \
    int SECP_CAT(secp_, SECP_GRP, _##id, _nsubs)(void) { return (int)(sizeof(subs) / sizeof(subs[0])); } \
    const struct secp_sub *SECP_CAT(secp_, SECP_GRP, _##id, _subs)(void) { return subs; } \
    int SECP_CAT(secp_, SECP_GRP, _##id, _gen)(int sub, struct secp_fin *f, unsigned char *rec) { \
        int r; \
        secp_f = f; \
        memset(rec, 0, subs[sub].in); \
        if (setjmp(secp_jb)) { \
            secp_armed = 0; \
            return -1; \
        } \
        secp_armed = 1; \
        r = gen_fn(sub, rec); \
        secp_armed = 0; \
        return r; \
    } \
    int SECP_CAT(secp_, SECP_GRP, _##id, _run)(int sub, const unsigned char *rec, unsigned char *out) { \
        memset(out, 0, subs[sub].out); \
        if (setjmp(secp_jb)) { \
            secp_armed = 0; \
            memset(out, 0, subs[sub].out); \
            return 1; \
        } \
        secp_armed = 1; \
        run_fn(sub, rec, out); \
        secp_armed = 0; \
        return 0; \
    }

#endif
