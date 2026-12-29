#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=walletreorg
TLAC_DEFAULT_CFG=reorgs_reload_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "reorgs_reload_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

tlac_ensure_wallet_lib
TLAC_SAN_EXTRA_SRCS=(wallet/wallet.cpp wallet/sqlite.cpp wallet/receive.cpp wallet/transaction.cpp)
tlac_use_node_libs "$WALLET_LIB"

tlac_fuzz_build
