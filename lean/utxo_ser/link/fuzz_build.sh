#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=UTXO_SER
FUZZ_NAME=utxo_ser
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static UtxoSer:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Wire)
FUZZ_IR_OBJS=(UtxoSer/Types UtxoSer/Amount UtxoSer/Script UtxoSer/Undo UtxoSer/DiskIndex UtxoSer/Ffi)
lean_fuzz_dep_ir consensus_ser ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/VarInt ConsensusSer/TxSer ConsensusSer/BlockSer
FUZZ_CORE_SRCS=(compressor.cpp pubkey.cpp script/script.cpp chain.cpp kernel/cs_main.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
