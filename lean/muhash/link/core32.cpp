#ifdef __SIZEOF_INT128__
#error "core32.cpp must be built without __SIZEOF_INT128__"
#endif
#define MUHASH_CORE_NS c32
#include <muhash_core.h>
static_assert(sizeof(Num3072::limb_t) == 4);
