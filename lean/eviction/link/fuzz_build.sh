#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=EVICTION
FUZZ_NAME=eviction
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Wire Common/StdSort)
FUZZ_IR_OBJS=(Eviction Proofs Ffi)
FUZZ_CORE_SRCS=(node/eviction.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIBS=(lib/libbitcoin_util.a)
lean_fuzz_build
