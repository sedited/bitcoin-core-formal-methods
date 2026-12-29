#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=coinstatsindex
TLAC_DEFAULT_CFG=fork_n5_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "fork_n5_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

CSI_N=$(sed -nE 's/^MC_N == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
CSI_BASE_H=$(sed -nE 's/^MC_BaseHeight == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
TLAC_HARNESS_CFLAGS=("-DCSI_N=${CSI_N:-5}" "-DCSI_BASE_H=${CSI_BASE_H:-0}")
TLAC_SAN_EXTRA_SRCS=(index/coinstatsindex.cpp index/base.cpp kernel/coinstats.cpp)
tlac_use_node_libs

tlac_fuzz_build
