#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=CONSENSUS_SER
FUZZ_NAME=consensus_ser
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Wire)
FUZZ_IR_OBJS=(ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/VarInt ConsensusSer/TxSer ConsensusSer/BlockSer ConsensusSer/Ffi)
FUZZ_CORE_SRCS=(primitives/transaction.cpp primitives/block.cpp script/script.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
