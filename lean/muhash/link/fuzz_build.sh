#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=MUHASH
FUZZ_NAME=muhash
FUZZ_LAKE_CMDS=("lake build Common:static Num3072:static MuHash:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/ChaCha20 Common/Wire)
FUZZ_IR_OBJS=(Num3072 MuHash Ffi)
FUZZ_CORE_SRCS=(crypto/muhash.cpp crypto/chacha20.cpp)
FUZZ_CORE_LIBS=(lib/libbitcoin_consensus.a lib/libbitcoin_crypto.a lib/libbitcoin_util.a)
FUZZ_HARNESS_CFLAGS=(-I"$L")
FUZZ_HARNESS_DEPS=("$L/muhash_core.h" "$L/muhash_io.h")
MUHASH_L32=(-U__SIZEOF_INT128__ -DNum3072=Num3072L32 -DMuHash3072=MuHash3072L32)

fuzz_extra_compile() {
  local h
  for h in "${FUZZ_HARNESS_DEPS[@]}"; do
    [ "$h" -nt "$OBJ/core32.o" ] && rm -f "$OBJ/core32.o"
  done
  lean_fuzz_compile_cpp "$(lean_fuzz_src crypto/muhash.cpp)" "$OBJ/crypto_muhash_l32.o" "${MUHASH_L32[@]}"
  lean_fuzz_compile_cpp "$L/core32.cpp" "$OBJ/core32.o" "${MUHASH_L32[@]}" -I"$L"
}

lean_fuzz_build
