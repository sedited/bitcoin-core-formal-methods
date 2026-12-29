#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=ARGS
FUZZ_NAME=args
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static BytesUtil:static Settings:static Config:static Args:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(BytesUtil Settings Config Args Ffi)
FUZZ_EXTRA_CFLAGS=(-I"$S/univalue/include")
FUZZ_CORE_SRCS=(common/args.cpp common/settings.cpp common/config.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=util
FUZZ_CORE_LIBS=(src/univalue/libunivalue.a)
lean_fuzz_build
