#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=transportconn
TLAC_DEFAULT_CFG=v1_reconn_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
PEER_PROTO=$(sed -nE 's/^MC_PeerProto == "(.*)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")

TLAC_HARNESS_CFLAGS=("-DTC_PEER_PROTO=\"$PEER_PROTO\"")
TLAC_SAN_EXTRA_SRCS=(net.cpp netbase.cpp bip324.cpp)
TLAC_EXTRA_SRCS_SKIP=(net_processing.cpp)
TLAC_CUSTOM_SRCS=("$L/fuzz_tlac_np.cpp")
TLAC_CUSTOM_DEPS=("$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)")
TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
tlac_use_node_libs

tlac_fuzz_build
