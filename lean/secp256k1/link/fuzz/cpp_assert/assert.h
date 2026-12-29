#include_next <assert.h>

#ifndef SECP_CPP_ASSERT_DECL
#define SECP_CPP_ASSERT_DECL
extern "C" [[noreturn]] void secp_cpp_assert_fail(const char* expr, const char* file, unsigned int line, const char* fn);
#endif

#ifndef NDEBUG
#undef assert
#define assert(expr) (static_cast<bool>(expr) ? void(0) : secp_cpp_assert_fail(#expr, __FILE__, __LINE__, __ASSERT_FUNCTION))
#endif
