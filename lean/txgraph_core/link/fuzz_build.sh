#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=TXGRAPH
FUZZ_NAME=txgraph_core
FUZZ_LAKE_CMDS=("lake build Common:static Linearize:static Stateful:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/FeeFrac Common/ChunkLinearize Common/Wire)
FUZZ_IR_OBJS=(Linearize Stateful Ffi)
FUZZ_CORE_SRCS=(util/feefrac.cpp txgraph.cpp)
FUZZ_CORE_LIB_SET=util
lean_fuzz_build
