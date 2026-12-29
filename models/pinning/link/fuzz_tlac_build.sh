#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=pinning
TLAC_DEFAULT_CFG=v3_truc_1p1c_main_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"

TLAC_SAN_EXTRA_SRCS=(
  node/txdownloadman_impl.cpp
  node/txorphanage.cpp
  node/miner.cpp
  policy/truc_policy.cpp
  policy/ephemeral_policy.cpp
  policy/rbf.cpp
  txrequest.cpp
  txmempool.cpp
)
tlac_use_node_libs

tlac_fuzz_build
