#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=TXCHECK
FUZZ_NAME=txcheck
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static TxCheck:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/SigOps Common/Wire)
FUZZ_IR_OBJS=(TxCheck/Core TxCheck/Verify TxCheck/Ffi)
FUZZ_CORE_SRCS=(consensus/tx_check.cpp consensus/tx_verify.cpp script/script.cpp script/interpreter.cpp chain.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
