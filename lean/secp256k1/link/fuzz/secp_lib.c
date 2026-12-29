#include <stdlib.h>

#ifdef SECP_LIB_THROW
__attribute__((noreturn)) void secp_lib_abort(void);
#define abort secp_lib_abort
#endif

#include "secp256k1.c"
#include "precomputed_ecmult.c"
#include "precomputed_ecmult_gen.c"

#include "secp_fuzz.h"

#ifdef SECP_LIB_THROW
volatile int secp_lib_armed;
__attribute__((noreturn)) void secp_lib_throw(void);

void secp_lib_abort(void) {
    if (secp_lib_armed) {
        secp_lib_armed = 0;
        secp_lib_throw();
    }
    secp_real_abort();
}
#endif
