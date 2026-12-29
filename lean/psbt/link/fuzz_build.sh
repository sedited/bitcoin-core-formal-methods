#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=PSBT
FUZZ_NAME=psbt
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static Psbt:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Sha256 Common/SigOps Common/Wire)
FUZZ_IR_OBJS=(Psbt/Types Psbt/Combiner Psbt/Codec Psbt/Finalize Psbt/Analyze Psbt/Ffi)
lean_fuzz_dep_ir consensus_ser ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/TxSer
FUZZ_CORE_SRCS=(psbt.cpp node/psbt.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
