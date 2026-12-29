#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=BIP352
FUZZ_NAME=bip352
FUZZ_LAKE_CMDS=("lake build" "lake build Common:static Bech32:static ConvertBits:static Ripemd160Sha1:static ScriptNum:static Timelock:static SigHash:static Secp256k1:static SigCache:static Solver:static Verify:static Bip352:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/Wire)
FUZZ_IR_OBJS=(Bip352/Types Bip352/Crypto Bip352/Address Bip352/Inputs Bip352/Ffi)
lean_fuzz_dep_ir bech32 Bech32
lean_fuzz_dep_ir strencodings ConvertBits
lean_fuzz_dep_ir script Ripemd160Sha1 ScriptNum Timelock SigHash Secp256k1 SigCache Solver Verify
FUZZ_CORE_SRCS=(common/bip352.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
