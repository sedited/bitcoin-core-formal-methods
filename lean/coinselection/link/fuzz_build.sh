#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=COINSELECTION
FUZZ_NAME=coinselection
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire Common/StdSort)
FUZZ_IR_OBJS=(Types BnB CoinGrinder Knapsack Ffi)
FUZZ_EXTRA_CFLAGS=(-DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION -DBOOST_NO_CXX98_FUNCTION_BASE -I"$S/univalue/include" -I"$S/minisketch/include")
FUZZ_CORE_SRCS=(wallet/coinselection.cpp)
FUZZ_CORE_LIB_SET=common
FUZZ_CORE_LIBS=(src/univalue/libunivalue.a)
lean_fuzz_build
