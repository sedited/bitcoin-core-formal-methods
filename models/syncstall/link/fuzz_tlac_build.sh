#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=syncstall
TLAC_DEFAULT_CFG=Fuzz_SyncStall
tlac_fuzz_init

if [ "$CFG" = "Fuzz_SyncStall" ]; then
  MODE_VAL=${SYNCSTALL_MODE:-invfork}
  ROLE_VAL=${SYNCSTALL_ROLE:-block}
  DF_VAL=${SYNCSTALL_DIRECT_FETCH:-FALSE}
  HTF_VAL=${SYNCSTALL_HSYNC_TIMEOUT_FIRST:-FALSE}
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/SyncStall.tla" "$O/fuzz_spec/SyncStall.tla"
  ln -sf "$L/../specs/SyncStallLink.tla" "$O/fuzz_spec/SyncStallLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_SyncStall.tla" << EOF
---- MODULE MC_Fuzz_SyncStall ----
EXTENDS SyncStallLink
MC_Mode == "$MODE_VAL"
MC_P1Role == "$ROLE_VAL"
MC_Mut == "none"
MC_WithVs == FALSE
MC_DirectFetch == $DF_VAL
MC_HsyncTimeoutFirst == $HTF_VAL
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_SyncStall.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  Mode <- MC_Mode
  P1Role <- MC_P1Role
  Mut <- MC_Mut
  WithVs <- MC_WithVs
  DirectFetch <- MC_DirectFetch
  HsyncTimeoutFirst <- MC_HsyncTimeoutFirst
INVARIANTS
  LinkTypeOK
  DescendantInvalidated
  BestHeaderNeverInvalid
  NoBanNeverDiscouraged
  BadI1SenderPunished
  LowWorkPresyncNoBlockIndex
  LaggingUnprotectedPeerEvicted
  BlockRelayNeverProtected
  DisconnectedPeerClean
  VsBlockCheckedFired
  VsTimeoutDecayDecoupled
  VsUpdatedTipCoalesced
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_SyncStall"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  MODE_VAL=$(sed -nE 's/^MC_Mode == "(.*)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  ROLE_VAL=$(sed -nE 's/^MC_P1Role == "(.*)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  DF_VAL=$(sed -nE 's/^MC_DirectFetch == (.*)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  HTF_VAL=$(sed -nE 's/^MC_HsyncTimeoutFirst == (.*)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

DF_NUM=0
[ "$DF_VAL" = "TRUE" ] && DF_NUM=1
HTF_NUM=0
[ "$HTF_VAL" = "TRUE" ] && HTF_NUM=1

TLAC_CFLAGS=(
  "-DSYNCSTALL_MODE=\"$MODE_VAL\""
  "-DSYNCSTALL_ROLE=\"$ROLE_VAL\""
  "-DSYNCSTALL_DIRECT_FETCH=$DF_NUM"
  "-DSYNCSTALL_HSYNC_TIMEOUT_FIRST=$HTF_NUM"
)
TLAC_SAN_EXTRA_SRCS=(headerssync.cpp net_processing.cpp)
tlac_use_node_libs

tlac_fuzz_build
