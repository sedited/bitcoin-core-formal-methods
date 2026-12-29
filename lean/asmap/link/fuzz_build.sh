#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=ASMAP
FUZZ_NAME=asmap
FUZZ_LAKE_CMDS=("lake build Common:static Asmap:static NetGroup:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(Asmap NetGroup Ffi)
FUZZ_CORE_SRCS=(util/asmap.cpp netgroup.cpp netaddress.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=util
lean_fuzz_build
