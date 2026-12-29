#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=reorgtxrelay
TLAC_DEFAULT_CFG=Fuzz_ReorgTxRelay
tlac_fuzz_init

if [ "$CFG" = "Fuzz_ReorgTxRelay" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/ReorgTxRelay.tla" "$O/fuzz_spec/ReorgTxRelay.tla"
  ln -sf "$L/../specs/ReorgTxRelayLink.tla" "$O/fuzz_spec/ReorgTxRelayLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_ReorgTxRelay.tla" << 'EOF'
---- MODULE MC_Fuzz_ReorgTxRelay ----
EXTENDS ReorgTxRelayLink
MC_Scenario == "async_race"
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_ReorgTxRelay.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  Scenario <- MC_Scenario
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  ComponentInvs
  ConfirmedNotInMempool
  MempoolOrphanDisjoint
  DrainedConfirmedCleaned
  SignalQueueBound
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_ReorgTxRelay"
  BIN_TAG=""
else
  tlac_run_cfgs "$CFG"
fi

if [ "$FUZZ_MODE" != cov ]; then
  TLAC_SAN_EXTRA_SRCS=(net_processing.cpp node/txdownloadman_impl.cpp node/txorphanage.cpp txrequest.cpp validationinterface.cpp)
fi
tlac_use_node_libs

tlac_fuzz_build
