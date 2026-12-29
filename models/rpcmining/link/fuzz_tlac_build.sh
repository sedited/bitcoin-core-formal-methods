#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=rpcmining
TLAC_DEFAULT_CFG=template_rpc_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"

TLAC_SAN_EXTRA_SRCS=(rpc/mining.cpp node/block_template_manager.cpp)
tlac_use_node_libs

tlac_fuzz_build
