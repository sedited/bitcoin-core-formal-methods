#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=coinscache
TLAC_DEFAULT_CFG=all_c1_o2
tlac_fuzz_init

tlac_run_cfgs link
SPEC_MOD="CoinsCache"
[ "$CFG" = "all_c1_o2" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

NC=$(sed -nE 's/^[[:space:]]*NC[[:space:]]*=[[:space:]]*([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg" | head -1)
NO=$(sed -nE 's/^[[:space:]]*NO[[:space:]]*=[[:space:]]*([0-9]+)/\1/p' "$SPEC_DIR/$CFG.cfg" | head -1)

TLAC_HARNESS_CFLAGS=(
  "-DCOINSCACHE_NC=${NC:-1}"
  "-DCOINSCACHE_NO=${NO:-2}"
)
TLAC_SAN_EXTRA_SRCS=(coins.cpp txdb.cpp)
tlac_use_node_libs --no-test-util

tlac_fuzz_build
