#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=CRYPTO_PRIM
FUZZ_NAME=crypto_prim
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Sha512:static Hmac:static Sha3:static Aes:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/Wire)
FUZZ_IR_OBJS=(Sha512 Hmac Sha3 Aes Ffi)
FUZZ_CORE_SRCS=(crypto/sha512.cpp crypto/hmac_sha256.cpp crypto/hmac_sha512.cpp crypto/sha3.cpp crypto/aes.cpp)
FUZZ_CORE_LIB_SET=crypto
lean_fuzz_build
