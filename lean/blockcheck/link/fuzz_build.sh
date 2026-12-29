#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=BLOCKCHECK
FUZZ_NAME=blockcheck
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static BlockCheckFfi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/Wire)
FUZZ_IR_OBJS=(BlockTypes Subsidy Mtp Merkle WitnessCommit HeaderCheck BlockCheck BlockCheckFfi)
FUZZ_EXTRA_CFLAGS=(-DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION)
FUZZ_CORE_SRCS=(consensus/merkle.cpp chain.cpp validation.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node_full
FUZZ_CORE_LIBS=(lib/libtest_util.a)
EXTRA_LDFLAGS="${EXTRA_LDFLAGS:-} -levent_pthreads -levent -lsqlite3"
lean_fuzz_build
