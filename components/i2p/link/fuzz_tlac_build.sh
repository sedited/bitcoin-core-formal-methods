#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=i2p
TLAC_DEFAULT_CFG=persistent_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "persistent_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

IS_TRANSIENT=0
if grep -q 'MC_Transient == TRUE' "$SPEC_DIR/$SPEC_MOD.tla"; then
  IS_TRANSIENT=1
fi

TLAC_HARNESS_CFLAGS=("-DI2P_TRANSIENT=$IS_TRANSIENT")
TLAC_SAN_EXTRA_SRCS=(i2p.cpp)
tlac_use_node_libs

tlac_fuzz_build
