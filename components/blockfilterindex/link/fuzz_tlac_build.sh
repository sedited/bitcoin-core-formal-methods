#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=blockfilterindex
TLAC_DEFAULT_CFG=fork_n5_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "fork_n5_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

BFI_N=$(sed -nE 's/^MC_N == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
TLAC_HARNESS_CFLAGS=("-DBFI_N=${BFI_N:-5}")
TLAC_SAN_EXTRA_SRCS=(index/blockfilterindex.cpp index/base.cpp)
tlac_use_node_libs

tlac_fuzz_build
