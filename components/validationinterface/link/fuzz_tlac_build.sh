#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=validationinterface
TLAC_DEFAULT_CFG=Fuzz_ValidationSignals
tlac_fuzz_init

VS_IS_IMM=0
VS_NSUBS=2
if [ "$CFG" = "Fuzz_ValidationSignals" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/ValidationSignals.tla" "$O/fuzz_spec/ValidationSignals.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_ValidationSignals.tla" << 'EOF'
---- MODULE MC_Fuzz_ValidationSignals ----
EXTENDS ValidationSignals
MC_Mode == "link_async"
MC_NSubs == 2
MC_MaxEvents == 2
MC_MaxSteps == 3
MC_FixSkipUnreg == FALSE
MC_FixSnapIter == FALSE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_ValidationSignals.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  NSubs <- MC_NSubs
  MaxEvents <- MC_MaxEvents
  MaxSteps <- MC_MaxSteps
  FixSkipUnreg <- MC_FixSkipUnreg
  FixSnapIter <- MC_FixSnapIter
  Mut <- MC_Mut
INVARIANTS
  TypeOK
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_ValidationSignals"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  MODE_VAL=$(sed -nE 's/^MC_Mode == "([^"]+)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  [ "$MODE_VAL" = "link_immediate" ] && VS_IS_IMM=1
  VS_NSUBS=$(sed -nE 's/^MC_NSubs == ([0-9]+)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

TLAC_HARNESS_CFLAGS=(
  "-DVS_IS_IMMEDIATE=$VS_IS_IMM"
  "-DVS_NSUBS=$VS_NSUBS"
)
TLAC_SAN_EXTRA_SRCS=(validationinterface.cpp)
tlac_use_node_libs --no-test-util

tlac_fuzz_build
