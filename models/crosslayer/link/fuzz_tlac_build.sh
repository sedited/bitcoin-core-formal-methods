#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=crosslayer
TLAC_DEFAULT_CFG=Fuzz_FlowThrottle
tlac_fuzz_init

if [ "$CFG" = "Fuzz_FlowThrottle" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/FlowThrottle.tla" "$O/fuzz_spec/FlowThrottle.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_FlowThrottle.tla" << 'EOF'
---- MODULE MC_Fuzz_FlowThrottle ----
EXTENDS FlowThrottle
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_FlowThrottle.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  BelowSendCapNeverPaused
  StalledPeerDisconnectedAt20m
  EmptyQueueNeverPaused
  UploadTargetBlocksUnpermittedHist
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_FlowThrottle"
  BIN_TAG="_flow"
else
  tlac_run_cfgs "$CFG"
fi

HARNESS_SRC="$L/fuzz_tlac_flowthrottle.cpp"
TLAC_SAN_EXTRA_SRCS=(net.cpp net_processing.cpp)

tlac_use_node_libs

tlac_fuzz_build
