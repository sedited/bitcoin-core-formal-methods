#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=walletchain
TLAC_DEFAULT_CFG=reorg_async_core
tlac_fuzz_init

if [ -n "${TLAC_BUILD_JOBS:-}" ] && [ "$TLAC_BUILD_JOBS" -lt "$TLAC_JOBS" ]; then
  TLAC_JOBS="$TLAC_BUILD_JOBS"
fi

tlac_run_cfgs "$CFG"
[ "$CFG" = "reorg_async_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

WC_ASYNC=1
if grep -q '^MC_AllowAsync == FALSE$' "$SPEC_DIR/MC_$CFG.tla"; then
  WC_ASYNC=0
fi

tlac_ensure_wallet_lib
TLAC_SAN_EXTRA_SRCS=(wallet/wallet.cpp wallet/scan.cpp wallet/receive.cpp wallet/transaction.cpp)
TLAC_HARNESS_CFLAGS=("-DWC_ALLOW_ASYNC=$WC_ASYNC")
tlac_use_node_libs "$WALLET_LIB"

tlac_fuzz_build
