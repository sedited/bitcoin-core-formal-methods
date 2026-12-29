#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=SCRIPT
FUZZ_NAME=script
FUZZ_LAKE_CMDS=("lake build Common:static Ripemd160Sha1:static ScriptNum:static Timelock:static SigHash:static Secp256k1:static Verify:static SigOps:static SigCache:static Solver:static Sign:static Descriptor:static Cost:static ScriptCost:static Ffi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/SigOps Common/Wire)
FUZZ_IR_OBJS=(Ripemd160Sha1 ScriptNum Timelock SigHash Secp256k1 Verify SigOps SigCache Solver Sign Descriptor Cost "ScriptCost/*" Ffi)
FUZZ_CORE_SRCS=(script/interpreter.cpp script/script.cpp consensus/tx_verify.cpp script/sigcache.cpp script/solver.cpp addresstype.cpp script/sign.cpp script/descriptor.cpp)
FUZZ_CORE_LIB_SET=node
lean_fuzz_build
