#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=MINISCRIPT
FUZZ_NAME=miniscript
FUZZ_LAKE_CMDS=("lake build Common:static Types:static Parse:static Satisfy:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(Types Parse Satisfy Ffi)
FUZZ_CORE_SRCS=(script/miniscript.cpp script/parsing.cpp script/script.cpp)
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
