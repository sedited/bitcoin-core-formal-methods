#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=pkgrelay
TLAC_DEFAULT_CFG=Fuzz_PkgRelay
tlac_fuzz_init

if [ "$CFG" = "Fuzz_PkgRelay" ]; then
  MODE_VAL=${PKGRELAY_MODE:-pkg}
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/PkgRelay.tla" "$O/fuzz_spec/PkgRelay.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_PkgRelay.tla" << EOF
---- MODULE MC_Fuzz_PkgRelay ----
EXTENDS PkgRelay
MC_Mode == "$MODE_VAL"
MC_Mut == "none"
====
EOF
  if [ "$MODE_VAL" = "truc" ]; then
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_PkgRelay.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ComponentInvs
  TrucMempoolConsistency
  TrucSiblingEvictionClean
  TipChangeClearsRejects
  OrphanOrRejectExclusive
CHECK_DEADLOCK FALSE
EOF
  elif [ "$MODE_VAL" = "policy" ]; then
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_PkgRelay.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ComponentInvs
  PolicyTrucValid
  NoBothSiblings
  ChildRequiresParent
  AcceptedOrphanCleared
  DisconnectFreesOrphans
CHECK_DEADLOCK FALSE
EOF
  else
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_PkgRelay.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ComponentInvs
  MempoolOrphanDisjoint
  WorksetRequiresOrphan
  MempoolParentForChild
  ReconsImpliesGpAvailable
  ConfFilterMatchesBlkA
  Direct1P1CRescues
  SamePeerChildAlwaysRescued
  ReconsCachedSetsFilter
  GetDataFetchesReconsParent
  DisconnectHandsOverOrphan
CHECK_DEADLOCK FALSE
EOF
  fi
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_PkgRelay"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

TLAC_SAN_EXTRA_SRCS=(node/txdownloadman_impl.cpp node/txorphanage.cpp policy/truc_policy.cpp policy/packages.cpp txrequest.cpp)
tlac_use_node_libs

tlac_fuzz_build
