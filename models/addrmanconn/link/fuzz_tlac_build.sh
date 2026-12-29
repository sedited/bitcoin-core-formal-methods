#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=addrmanconn
TLAC_DEFAULT_CFG=Fuzz_AddrManConn
tlac_fuzz_init

if [ "$CFG" = "Fuzz_AddrManConn" ]; then
  MODE_VAL=${ADDRMANCONN_MODE:-anchor_fetch}
  EN_RELAY=FALSE
  EN_RELAY_PUSH=FALSE
  EN_FEELER=FALSE
  EN_ANCHOR=FALSE
  EN_FETCHADD=FALSE
  case "$MODE_VAL" in
    anchor_fetch) EN_ANCHOR=TRUE; EN_FETCHADD=TRUE ;;
    relay_anchor) EN_RELAY=TRUE; EN_ANCHOR=TRUE ;;
    relay_push) EN_RELAY=TRUE; EN_RELAY_PUSH=TRUE ;;
    relay) EN_RELAY=TRUE ;;
    feeler) EN_FEELER=TRUE ;;
    anchor) EN_ANCHOR=TRUE ;;
    fetchadd) EN_FETCHADD=TRUE ;;
    *) echo "unknown ADDRMANCONN_MODE: $MODE_VAL" >&2; exit 2 ;;
  esac
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/AddrManConn.tla" "$O/fuzz_spec/AddrManConn.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_AddrManConn.tla" << EOF
---- MODULE MC_Fuzz_AddrManConn ----
EXTENDS AddrManConn
MC_EnableRelay == $EN_RELAY
MC_EnableRelayPush == $EN_RELAY_PUSH
MC_EnableFeeler == $EN_FEELER
MC_EnableAnchor == $EN_ANCHOR
MC_EnableFetchAdd == $EN_FETCHADD
MC_FetchByName == FALSE
MC_NameLookup == TRUE
MC_NameProxy == FALSE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_AddrManConn.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  EnableRelay <- MC_EnableRelay
  EnableRelayPush <- MC_EnableRelayPush
  EnableFeeler <- MC_EnableFeeler
  EnableAnchor <- MC_EnableAnchor
  EnableFetchAdd <- MC_EnableFetchAdd
  FetchByName <- MC_FetchByName
  NameLookup <- MC_NameLookup
  NameProxy <- MC_NameProxy
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  OutFullRejectsZeroService
  BlockRelayNoAddrRelay
  ClearPreservesDiscouraged
  RelayAddsToAddrman
  ProcessAddrsFiltersBanned
  AddrPermNeverServedBanned
  AddrPermNeverRateLimited
  ComponentInvs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_AddrManConn"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  EN_RELAY=$(sed -nE 's/^MC_EnableRelay == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
  EN_RELAY_PUSH=$(sed -nE 's/^MC_EnableRelayPush == (TRUE|FALSE)$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

ENABLE_RELAY_INT=0
if [ "$EN_RELAY" = "TRUE" ] || [ "$EN_RELAY_PUSH" = "TRUE" ]; then
  ENABLE_RELAY_INT=1
fi
const_int() {
  [ "$(sed -nE "s/^MC_$1 == (TRUE|FALSE)\$/\1/p" "$SPEC_DIR/$SPEC_MOD.tla")" = "TRUE" ] && echo 1 || echo 0
}

TLAC_CFLAGS=(
  "-DADDRMANCONN_ENABLE_RELAY=$ENABLE_RELAY_INT"
  "-DADDRMANCONN_FETCH_BY_NAME=$(const_int FetchByName)"
  "-DADDRMANCONN_NAME_LOOKUP=$(const_int NameLookup)"
  "-DADDRMANCONN_NAME_PROXY=$(const_int NameProxy)"
)
TLAC_SAN_EXTRA_SRCS=(net.cpp addrman.cpp banman.cpp net_processing.cpp net_permissions.cpp)
tlac_use_node_libs

tlac_fuzz_build
