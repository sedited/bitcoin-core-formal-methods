#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=FILTERS
FUZZ_NAME=filters
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static Ffi:static")
FUZZ_IR_FIND_EXCLUDE=('Main.c.o.export')
FUZZ_COMMON_OBJS=(Common/Bytes Common/SipHash Common/CompactSize Common/Wire)
lean_fuzz_dep_ir consensus_ser ConsensusSer ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/VarInt ConsensusSer/TxSer ConsensusSer/BlockSer ConsensusSer/TxWeight ConsensusSer/CostBounds
FUZZ_CORE_SRCS=(crypto/siphash.cpp hash.cpp common/bloom.cpp blockfilter.cpp)
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
