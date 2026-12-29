#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=feereorg
TLAC_DEFAULT_CFG=Fuzz_FeeReorg
tlac_fuzz_init

if [ "$CFG" = "Fuzz_FeeReorg" ]; then
  MODE_VAL=${FEEREORG_MODE:-reorg}
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/FeeReorg.tla" "$O/fuzz_spec/FeeReorg.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_FeeReorg.tla" << EOF
---- MODULE MC_Fuzz_FeeReorg ----
EXTENDS FeeReorg
MC_Mode == "$MODE_VAL"
MC_Mut == "none"
====
EOF
  if [ "$MODE_VAL" = "policy" ]; then
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_FeeReorg.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  PrioFloorEnforced
  RbfReplacesAndUntracks
  RbfAgedRecordsFail
  PkgNeverTracked
  TrucSibExclusivity
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  else
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_FeeReorg.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ReorgBypassNeverTracked
  HeightMismatchTxMUnseen
  ConfAndMempoolDisjoint
  ReorgChildRequiresParent
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  fi
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_FeeReorg"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(policy/fees/block_policy_estimator.cpp policy/fees/estimator_man.cpp policy/fees/mempool_estimator.cpp txmempool.cpp policy/truc_policy.cpp)
tlac_use_node_libs

tlac_fuzz_build
