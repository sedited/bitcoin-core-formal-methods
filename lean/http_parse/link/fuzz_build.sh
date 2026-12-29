#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=HTTPSERVER
FUZZ_NAME=http_parse
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(HttpSpec Ffi)
FUZZ_EXTRA_CFLAGS=(-DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION -DBOOST_NO_CXX98_FUNCTION_BASE -DENABLE_EMBEDDED_ASMAP=1 -I"$S/univalue/include" -I"$S/leveldb/include" -I"$S/minisketch/include")
FUZZ_CORE_SRCS=(httpserver.cpp util/string.cpp util/strencodings.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node_full
lean_fuzz_build
