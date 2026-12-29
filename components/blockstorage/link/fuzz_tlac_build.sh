#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=blockstorage
TLAC_DEFAULT_CFG=prune_reload_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "prune_reload_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

TLAC_SAN_EXTRA_SRCS=(node/blockstorage.cpp)
tlac_use_node_libs

tlac_fuzz_build
