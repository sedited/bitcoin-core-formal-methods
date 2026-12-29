#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=rpcmempool
TLAC_DEFAULT_CFG=core_rpc_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"

TLAC_SAN_EXTRA_SRCS=(rpc/mempool.cpp node/transaction.cpp policy/packages.cpp)
tlac_use_node_libs

tlac_fuzz_build
