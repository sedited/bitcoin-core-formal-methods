#!/bin/bash
set -e
L=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$L/../../.." && pwd)
source "$ROOT/tools/lean_fuzz_common.sh"
FUZZ_ENV_PREFIX=STRENCODINGS
FUZZ_NAME=strencodings
FUZZ_LAKE_CMDS=("lake build Common:static Ripemd160Sha1:static SigHash:static Secp256k1:static ConvertBits:static Base64:static Base32:static Hex:static Parsers:static Address:static SignMessage:static StrEncodingsFfi:static")
FUZZ_COMMON_OBJS=(Common/Bytes Common/Sha256 Common/Wire)
FUZZ_IR_OBJS=(ConvertBits Base64 Base32 Hex Parsers Address SignMessage StrEncodingsFfi)
lean_fuzz_dep_ir script Ripemd160Sha1 SigHash Secp256k1
FUZZ_CORE_SRCS=(util/strencodings.cpp crypto/hex_base.cpp common/signmessage.cpp)
FUZZ_ALLOW_MULTIDEF=1
FUZZ_CORE_LIB_SET=common
FUZZ_CORE_LIBS=(src/univalue/libunivalue.a)
lean_fuzz_build
