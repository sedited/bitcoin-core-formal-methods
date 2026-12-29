#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=BECH32
FUZZ_NAME=bech32
FUZZ_LAKE_CMDS=("lake build Common:static Bech32:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(Bech32 Ffi)
FUZZ_CORE_SRCS=(bech32.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIBS=(lib/libbitcoin_common.a lib/libbitcoin_util.a)
lean_fuzz_build
