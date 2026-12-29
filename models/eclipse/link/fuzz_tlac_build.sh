#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=eclipse
TLAC_DEFAULT_CFG=restart_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
MODE_VAL=$(sed -nE 's/^MC_Mode == "(.*)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")

TLAC_CFLAGS=(
  "-DECLIPSE_MODE=\"$MODE_VAL\""
)
TLAC_SAN_EXTRA_SRCS=(addrman.cpp addrdb.cpp netgroup.cpp net.cpp net_processing.cpp headerssync.cpp blockencodings.cpp node/eviction.cpp)
TLAC_WRAP_FLAGS=(-Wl,--wrap=_ZNK7AddrMan6SelectEbRKSt13unordered_setI7NetworkSt4hashIS1_ESt8equal_toIS1_ESaIS1_EE)
tlac_use_node_libs

tlac_fuzz_build
