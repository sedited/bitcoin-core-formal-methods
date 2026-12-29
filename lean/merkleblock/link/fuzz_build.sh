#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=MERKLEBLOCK
FUZZ_NAME=merkleblock
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static BlockTypes:static Merkle:static MerkleBlock:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Sha256 Common/Wire)
FUZZ_IR_OBJS=(MerkleBlock/Types MerkleBlock/Bits MerkleBlock/Tree MerkleBlock/Ffi)
lean_fuzz_dep_ir consensus_ser ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/TxSer ConsensusSer/BlockSer
lean_fuzz_dep_ir blockcheck BlockTypes Merkle
FUZZ_CORE_SRCS=(merkleblock.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
