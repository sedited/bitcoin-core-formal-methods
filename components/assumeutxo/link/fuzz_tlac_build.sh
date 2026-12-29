#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=assumeutxo
TLAC_DEFAULT_CFG=corrupt_one_restart
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "corrupt_one_restart" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

TLAC_SAN_EXTRA_SRCS=(validation.cpp node/chainstate.cpp)
tlac_use_node_libs

tlac_fuzz_build
