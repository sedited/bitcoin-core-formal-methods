#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=sigcacheseam
TLAC_DEFAULT_CFG=Fuzz_SigCacheSeam
TLAC_BFS_DEFAULT_CFG=standard_parallel_core
tlac_fuzz_init

if [ "$CFG" = "Fuzz_SigCacheSeam" ]; then
  MODE_VAL=${SIGCACHESEAM_MODE:-std_par}
  case "$MODE_VAL" in
    std_par|std_seq|flags) ;;
    *) echo "unknown SIGCACHESEAM_MODE: $MODE_VAL" >&2; exit 2 ;;
  esac
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/SigCacheSeam.tla" "$O/fuzz_spec/SigCacheSeam.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_SigCacheSeam.tla" << EOF
---- MODULE MC_Fuzz_SigCacheSeam ----
EXTENDS SigCacheSeam
MC_Mode == "$MODE_VAL"
MC_Mut == "none"
====
EOF
  if [ "$MODE_VAL" = "flags" ]; then
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_SigCacheSeam.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  SoftforkFlagKeyPreventsPreActivationBypass
  SameTxidDiffWitnessMempoolReject
  ConfAndMempoolDisjoint
CHECK_DEADLOCK FALSE
EOF
  else
    tlac_write_if_changed "$O/fuzz_spec/Fuzz_SigCacheSeam.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mode <- MC_Mode
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  HighSBlockedByPolicyEvenIfSigCached
  ReorgResurrectEnforcesPolicy
  WitnessMalleationNoCacheBypass
  ConnectBlockMarksCacheDiscardable
  SameTxidDiffWitnessMempoolReject
  ConfAndMempoolDisjoint
CHECK_DEADLOCK FALSE
EOF
  fi
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_SigCacheSeam"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
  MODE_VAL=$(sed -nE 's/^MC_Mode == "([^"]+)"$/\1/p' "$SPEC_DIR/$SPEC_MOD.tla")
fi

TLAC_CFLAGS=("-DSIGCACHESEAM_MODE=\"$MODE_VAL\"")
TLAC_SAN_EXTRA_SRCS=(script/sigcache.cpp policy/packages.cpp txmempool.cpp)
tlac_use_node_libs

tlac_fuzz_build
