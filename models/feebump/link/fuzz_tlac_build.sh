#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=feebump
TLAC_DEFAULT_CFG=normal_core
tlac_fuzz_init

if [ -n "${TLAC_BUILD_JOBS:-}" ] && [ "$TLAC_BUILD_JOBS" -lt "$TLAC_JOBS" ]; then
  TLAC_JOBS="$TLAC_BUILD_JOBS"
fi

tlac_run_cfgs "$CFG"
[ "$CFG" = "normal_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

FB_MODE=0
if grep -q '^MC_OrigMode == "two_change"$' "$SPEC_DIR/MC_$CFG.tla"; then
  FB_MODE=1
elif grep -q '^MC_OrigMode == "cpfp"$' "$SPEC_DIR/MC_$CFG.tla"; then
  FB_MODE=2
fi

FB_EXTRA_CONF=0
if grep -q '^MC_HasExtraConf == TRUE$' "$SPEC_DIR/MC_$CFG.tla"; then
  FB_EXTRA_CONF=1
fi

FB_UNCONF=0
if grep -q '^MC_HasUnconfCoin == TRUE$' "$SPEC_DIR/MC_$CFG.tla"; then
  FB_UNCONF=1
fi

tlac_ensure_wallet_lib
TLAC_SAN_EXTRA_SRCS=(wallet/feebumper.cpp wallet/spend.cpp wallet/wallet.cpp wallet/receive.cpp wallet/fees.cpp node/mini_miner.cpp)
TLAC_HARNESS_CFLAGS=("-DFB_MODE=$FB_MODE" "-DFB_EXTRA_CONF=$FB_EXTRA_CONF" "-DFB_UNCONF=$FB_UNCONF")
tlac_use_node_libs "$WALLET_LIB"

tlac_fuzz_build
