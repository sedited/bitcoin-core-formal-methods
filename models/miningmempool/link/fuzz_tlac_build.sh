#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=miningmempool
TLAC_DEFAULT_CFG=Fuzz_MiningMempool
tlac_fuzz_init

if [ "$CFG" = "Fuzz_MiningMempool" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/MiningMempool.tla" "$O/fuzz_spec/MiningMempool.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_MiningMempool.tla" << 'EOF'
---- MODULE MC_Fuzz_MiningMempool ----
EXTENDS MiningMempool
MC_MaxTxUpd == 250
MC_AllowIntr == TRUE
MC_AllowPreMpPrio == TRUE
MC_AllowCatcherSteps == FALSE
MC_AllowBounds == TRUE
MC_AllowSigop == TRUE
MC_AllowBailout == FALSE
MC_AllowMinerLimits == FALSE
MC_AllowWaitBounds == TRUE
MC_AllowMinDiff == TRUE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_MiningMempool.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  MaxTxUpd <- MC_MaxTxUpd
  AllowIntr <- MC_AllowIntr
  AllowPreMpPrio <- MC_AllowPreMpPrio
  AllowCatcherSteps <- MC_AllowCatcherSteps
  AllowBounds <- MC_AllowBounds
  AllowSigop <- MC_AllowSigop
  AllowBailout <- MC_AllowBailout
  AllowMinerLimits <- MC_AllowMinerLimits
  AllowWaitBounds <- MC_AllowWaitBounds
  AllowMinDiff <- MC_AllowMinDiff
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ValTipTracksTip
  TemplateTopological
  TemplateNoDoubleConfirm
  MempoolConsistentWithTip
  NoPrioOnConfirmed
  ComponentInvs
  CatcherUnregisteredAfterSubmitInv
  CatcherLifecycleInv
  SigopChunkNotFalselySkipped
  BailoutWorkBounded
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_MiningMempool"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(node/miner.cpp txmempool.cpp txgraph.cpp policy/truc_policy.cpp)
TLAC_EXTRA_SRC_CFLAGS=(-DABORT_ON_FAILED_ASSUME)
tlac_use_node_libs

tlac_fuzz_build
