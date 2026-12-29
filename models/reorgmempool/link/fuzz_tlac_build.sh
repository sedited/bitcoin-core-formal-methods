#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=reorgmempool
TLAC_DEFAULT_CFG=Fuzz_ReorgMempool
tlac_fuzz_init

if [ "$CFG" = "Fuzz_ReorgMempool" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/ReorgMempool.tla" "$O/fuzz_spec/ReorgMempool.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_ReorgMempool.tla" << 'EOF'
---- MODULE MC_Fuzz_ReorgMempool ----
EXTENDS ReorgMempool
MC_WithMaturity == TRUE
MC_WithAsyncSignals == FALSE
MC_WithLtChild == FALSE
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_ReorgMempool.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  WithMaturity <- MC_WithMaturity
  WithAsyncSignals <- MC_WithAsyncSignals
  WithLtChild <- MC_WithLtChild
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ComponentInvs
  ClusterSizeBound
  NoConflictingConfirmAndMempool
  ChildrenRequireP
  MempoolMaturityAndFinality
  OrphanConsistency
  ConflictOrphanEvictedByBlock
  ReorgReinsertsZeroFeeP
  NoSibEvictAfterTrucViolation
  NoMempoolCycleOrDanglingDep
  ReorgPreservesValidBelowLimit
  ReorgFeeratePreserved
  BackToBackReorgNoStaleChild
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_ReorgMempool"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

if [ "$FUZZ_MODE" != cov ]; then
  TLAC_SAN_EXTRA_SRCS=(policy/truc_policy.cpp node/txorphanage.cpp node/txdownloadman_impl.cpp txrequest.cpp txgraph.cpp)
fi
tlac_use_node_libs

tlac_fuzz_build
