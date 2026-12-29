#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=netevict
TLAC_DEFAULT_CFG=Fuzz_NetEvict
tlac_fuzz_init

if [ "$CFG" = "Fuzz_NetEvict" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/NetEvict.tla" "$O/fuzz_spec/NetEvict.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_NetEvict.tla" << 'EOF'
---- MODULE MC_Fuzz_NetEvict ----
EXTENDS NetEvict
MC_Slot4Perm == "NONE"
MC_EnableIn == TRUE
MC_OutMode == "ALL"
MC_EnableTxCap == TRUE
MC_BanMode == "ALL"
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_NetEvict.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Slot4Perm <- MC_Slot4Perm
  EnableIn <- MC_EnableIn
  OutMode <- MC_OutMode
  EnableTxCap <- MC_EnableTxCap
  BanMode <- MC_BanMode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  LiveInboundBounded
  NoBanNeverEvicted
  NoBanNeverDiscouraged
  DownloadNotNoBan
  OnionNeverDiscouraged
  OnionNoAddressWhitelist
  GrantConservation
  NoV2FallbackDoubleAttempt
  NoAddrManRefreshOnBlockRelay
  ClearPreservesDiscouraged
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_NetEvict"
  SLOT4_PERM="NONE"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  SLOT4_PERM=$(sed -nE 's/^MC_Slot4Perm == "(.*)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

TLAC_CFLAGS=("-DNETEVICT_SLOT4_PERM=\"$SLOT4_PERM\"")
TLAC_SAN_EXTRA_SRCS=(net.cpp banman.cpp addrman.cpp)
tlac_use_node_libs

tlac_fuzz_build
