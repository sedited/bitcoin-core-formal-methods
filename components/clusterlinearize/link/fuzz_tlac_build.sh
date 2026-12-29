#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=clusterlinearize
TLAC_DEFAULT_CFG=linearize_tx3_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "linearize_tx3_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

MAX_TX=$(awk '/^MC_MaxTx == / {print $3; exit}' "$SPEC_DIR/$SPEC_MOD.tla")
TLAC_HARNESS_CFLAGS=("-DCLUSTERLINEARIZE_MAX_TX=${MAX_TX:-4}")
TLAC_SAN_EXTRA_SRCS=(util/feefrac.cpp)
TLAC_CORE_LIBS=(
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
)

tlac_fuzz_build
