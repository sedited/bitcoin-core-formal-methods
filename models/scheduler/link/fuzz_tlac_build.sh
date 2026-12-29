#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=scheduler
TLAC_DEFAULT_CFG=Fuzz_Scheduler
tlac_fuzz_init

IS_LINK_SCHED=1

if [ "$CFG" = "Fuzz_Scheduler" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/Scheduler.tla" "$O/fuzz_spec/Scheduler.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_Scheduler.tla" << 'EOF'
---- MODULE MC_Fuzz_Scheduler ----
EXTENDS Scheduler
MC_Mode == "link_sched"
MC_NW == 1
MC_MaxTasks == 2
MC_MaxSteps == 4
MC_FixPrematureExec == FALSE
MC_FixFlushNoResched == FALSE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_Scheduler.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  NW <- MC_NW
  MaxTasks <- MC_MaxTasks
  MaxSteps <- MC_MaxSteps
  FixPrematureExec <- MC_FixPrematureExec
  FixFlushNoResched <- MC_FixFlushNoResched
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  NoPrematureExecInv
  DeadlineOrderInv
  NoDroppedOnStopInv
  DrainCompleteInv
  DestructorSafeInv
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_Scheduler"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  MODE_VAL=$(sed -nE 's/^MC_Mode == "([^"]+)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  if [ "$MODE_VAL" = "link_sched" ] || [ "$MODE_VAL" = "link_every" ]; then
    IS_LINK_SCHED=1
  else
    IS_LINK_SCHED=0
  fi
fi

TLAC_CFLAGS=("-DSCHEDULER_IS_LINK_SCHED=$IS_LINK_SCHED")
TLAC_SAN_EXTRA_SRCS=(scheduler.cpp)
tlac_use_node_libs --no-test-util

tlac_fuzz_build
