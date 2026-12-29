#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=CLUSTERLIN
FUZZ_NAME=clusterlinearize
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ClusterLinearize:static")
FUZZ_COMMON_OBJS=(Common/FeeFrac Common/FeeFracCore Common/ChunkLinearize Common/Wire)
FUZZ_IR_OBJS=(ClusterLinearize/Graph ClusterLinearize/Sfl ClusterLinearize/Ffi)
FUZZ_CORE_SRCS=(util/feefrac.cpp)
FUZZ_CORE_LIB_SET=util
lean_fuzz_build
