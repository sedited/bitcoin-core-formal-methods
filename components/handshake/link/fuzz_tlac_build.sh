#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=handshake
TLAC_DEFAULT_CFG=Fuzz_Handshake
tlac_fuzz_init

SPEC_MOD="Handshake"
if [ "$CFG" = "Fuzz_Handshake" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/Handshake.tla" "$O/fuzz_spec/Handshake.tla"
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_Handshake.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
    Conn = "in"
    PAddr = "routable"
    Vers = {31799, 70015, 70016, 70017}
    PVer = 70017
    Honest = FALSE
    ReconOn = TRUE
    Types = {"version", "verack", "wtxidrelay", "sendaddrv2", "sendtxrcncl", "sendheaders", "sendcmpct", "feature", "feefilter", "ping", "version_long"}
    B = 5
    Mut = "none"
INVARIANTS
    TypeOK
    WtxidBoth
    Addrv2Sent
    ReconNeedsWtxid
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  HS_CONN=0
  HS_ROUTABLE=1
  HS_RECON=1
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  CONN_VAL=$(sed -nE 's/^[[:space:]]*Conn = "([^"]+)"/\1/p' "$SPEC_DIR/$CFG.cfg")
  RECON_VAL=$(sed -nE 's/^[[:space:]]*ReconOn = (TRUE|FALSE)/\1/p' "$SPEC_DIR/$CFG.cfg")
  PADDR_VAL=$(sed -nE 's/^[[:space:]]*PAddr = "([^"]+)"/\1/p' "$SPEC_DIR/$CFG.cfg")
  case "$CONN_VAL" in
    in) HS_CONN=0 ;;
    out) HS_CONN=1 ;;
    block) HS_CONN=2 ;;
    *) echo "unknown Conn: $CONN_VAL" >&2; exit 1 ;;
  esac
  HS_ROUTABLE=0
  [ "$PADDR_VAL" = "routable" ] && HS_ROUTABLE=1
  HS_RECON=0
  [ "$RECON_VAL" = "TRUE" ] && HS_RECON=1
fi

TLAC_HARNESS_CFLAGS=(
  "-DHANDSHAKE_CONN=$HS_CONN"
  "-DHANDSHAKE_ROUTABLE=$HS_ROUTABLE"
  "-DHANDSHAKE_RECON=$HS_RECON"
)
TLAC_EXTRA_SRCS_SKIP=(net_processing.cpp node/txreconciliation.cpp)
TLAC_CUSTOM_SRCS=("$L/fuzz_tlac_np.cpp" "$L/fuzz_tlac_rc.cpp")
TLAC_CUSTOM_DEPS=("$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)" "$(tlac_src node/txreconciliation.cpp)" "$(tlac_src node/txreconciliation.h)")
TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
tlac_use_node_libs

tlac_fuzz_build
