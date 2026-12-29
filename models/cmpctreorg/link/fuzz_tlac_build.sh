#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=cmpctreorg
TLAC_DEFAULT_CFG=Fuzz_CmpctReorg
tlac_fuzz_init

if [ "$CFG" = "Fuzz_CmpctReorg" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/CmpctReorg.tla" "$O/fuzz_spec/CmpctReorg.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_CmpctReorg.tla" << 'EOF'
---- MODULE MC_Fuzz_CmpctReorg ----
EXTENDS CmpctReorg
MC_WithBad == FALSE
MC_WithVs == FALSE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_CmpctReorg.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  WithBad <- MC_WithBad
  WithVs <- MC_WithVs
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  MempoolBlockDisjoint
  ReorgDominance
  InFlightDataDisjoint
  FailedFallbackBenign
  ExtraRingRescuesRbf
  InvalidAndDoubleFailPunished
  CompactBadExempt
  FastAnnounceMonotonic
  NewPowBeforeDiskWrite
  BlockSourceCleaned
  HbPromotionSound
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_CmpctReorg"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(blockencodings.cpp node/txorphanage.cpp)
tlac_use_node_libs

tlac_fuzz_build
