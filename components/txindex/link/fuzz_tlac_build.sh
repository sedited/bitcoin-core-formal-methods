#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txindex
TLAC_DEFAULT_CFG=fork_n5_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "fork_n5_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

TXI_N=$(sed -nE 's/^MC_N == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
TXI_LEGACY=$(sed -nE 's/^MC_LegacyTip == (-?[0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
TLAC_HARNESS_CFLAGS=("-DTXI_N=${TXI_N:-5}" "-DTXI_LEGACY=${TXI_LEGACY:--1}")
TLAC_SAN_EXTRA_SRCS=(index/txindex.cpp index/base.cpp)
tlac_use_node_libs

tlac_fuzz_build
