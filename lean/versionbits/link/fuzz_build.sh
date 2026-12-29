#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=VERSIONBITS
FUZZ_NAME=versionbits
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static VersionBits:static")
FUZZ_COMMON_OBJS=(Common/Wire)
FUZZ_IR_OBJS=(VersionBits/Types VersionBits/Fsm VersionBits/DeploymentStatus VersionBits/Ffi)
FUZZ_CORE_SRCS=(versionbits.cpp chain.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
