#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=CMPCTBLOCK
FUZZ_NAME=cmpctblock
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Sha256 Common/SipHash Common/Wire)
FUZZ_IR_OBJS=(CmpctBlock WireSer Ffi)
lean_fuzz_dep_ir consensus_ser ConsensusSer ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/VarInt ConsensusSer/TxSer ConsensusSer/BlockSer ConsensusSer/TxWeight ConsensusSer/CostBounds
FUZZ_EXTRA_CFLAGS=(-DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION)
FUZZ_CORE_SRCS=(blockencodings.cpp crypto/siphash.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node_full
lean_fuzz_build
