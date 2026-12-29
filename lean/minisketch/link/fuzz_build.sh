#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=MINISKETCH
FUZZ_NAME=minisketch
FUZZ_LAKE_CMDS=("lake build Common:static GF2:static FalsePositives:static Codec:static Decode:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(GF2 FalsePositives Codec Decode Ffi)
FUZZ_CORE_SRCS=(minisketch/src/minisketch.cpp minisketch/src/fields/generic_4bytes.cpp)
FUZZ_EXTRA_CFLAGS=(-DDISABLE_DEFAULT_FIELDS -DENABLE_FIELD_32 -DHAVE_CLMUL)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIBS=(src/libminisketch.a)
FUZZ_HARNESS_CFLAGS=(-I"$S/minisketch/include")
lean_fuzz_build
