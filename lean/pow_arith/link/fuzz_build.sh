#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=POW
FUZZ_NAME=pow_arith
FUZZ_LAKE_CMDS=("lake build Common:static PowArith:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(PowArith/Arith256 PowArith/Pow PowArith/Ffi)
FUZZ_CORE_SRCS=(pow.cpp arith_uint256.cpp chain.cpp)
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
