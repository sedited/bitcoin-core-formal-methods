#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=NET_SER
FUZZ_NAME=net_ser
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static ConsensusSer:static NetSer:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/CompactSize Common/Wire)
FUZZ_IR_OBJS=(NetSer/Types NetSer/NetAddr NetSer/Envelope NetSer/Ffi)
lean_fuzz_dep_ir consensus_ser ConsensusSer/Types ConsensusSer/CompactSize ConsensusSer/TxSer
FUZZ_CORE_SRCS=(netaddress.cpp protocol.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=common
lean_fuzz_build
