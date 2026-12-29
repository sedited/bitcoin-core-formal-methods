#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=assumeutxoprune
TLAC_DEFAULT_CFG=Fuzz_AssumeUtxoPrune
tlac_fuzz_init

if [ "$CFG" = "Fuzz_AssumeUtxoPrune" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/AssumeUtxoPrune.tla" "$O/fuzz_spec/AssumeUtxoPrune.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_AssumeUtxoPrune.tla" << 'EOF'
---- MODULE MC_Fuzz_AssumeUtxoPrune ----
EXTENDS AssumeUtxoPrune
MC_AllowPreSnapBlk == FALSE
MC_MaxRestarts == 5
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_AssumeUtxoPrune.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  AllowPreSnapBlk <- MC_AllowPreSnapBlk
  MaxRestarts <- MC_MaxRestarts
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  NoPreSnapFilePrunedWhileUnval
  TipFileNeverPruned
  BlockfileTypeIsolation
  PruneRespectsMinBlocks
  SnapHeightMatchesChainstates
  LockRewoundOnReorg
  PruneLockProtected111
  NoUndoCursorCrash
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_AssumeUtxoPrune"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(node/blockstorage.cpp node/chainstate.cpp node/utxo_snapshot.cpp)
tlac_use_node_libs

tlac_fuzz_build
