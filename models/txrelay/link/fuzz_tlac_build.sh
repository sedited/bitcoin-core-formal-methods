#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txrelay
TLAC_DEFAULT_CFG=Fuzz_TxRelay
tlac_fuzz_init

IS_DOS=0
if [ "$CFG" = "Fuzz_TxRelay" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/TxRelay.tla" "$O/fuzz_spec/TxRelay.tla"
  ln -sf "$L/../specs/TxRelayLink.tla" "$O/fuzz_spec/TxRelayLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_TxRelay.tla" << 'EOF'
---- MODULE MC_Fuzz_TxRelay ----
EXTENDS TxRelayLink, TLC
MC_H == {"n1", "n2", "n3"}
MC_A == {"a"}
MC_Out == {<<"n1", "n2">>, <<"n2", "n3">>, <<"n2", "a">>, <<"n1", "a">>}
MC_Txs == {"t1", "t2", "t3", "x"}
MC_Bad == {"x"}
MC_Par == ("t1" :> "none" @@ "t2" :> "t1" @@ "t3" :> "none" @@ "x" :> "none")
MC_Origin == ("t1" :> "n1" @@ "t2" :> "n1" @@ "t3" :> "n1" @@ "x" :> "a")
MC_Low == {}
MC_FF == {}
MC_TxidL == {}
MC_Fresh == {}
MC_NoBan == FALSE
MC_Rebro == FALSE
MC_Kin == 1
MC_Kout == 1
MC_G == 1
MC_NP == 1
MC_TD == 1
MC_Budget == 4
MC_AgeMax == 12
MC_Bound == 12
MC_Mut == "none"
MC_AdvGD == TRUE
MC_BlkTxs == {"t3"}
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_TxRelay.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  H <- MC_H
  A <- MC_A
  Out <- MC_Out
  Txs <- MC_Txs
  Bad <- MC_Bad
  Par <- MC_Par
  Origin <- MC_Origin
  Low <- MC_Low
  FF <- MC_FF
  TxidL <- MC_TxidL
  Fresh <- MC_Fresh
  NoBan <- MC_NoBan
  Rebro <- MC_Rebro
  Kin <- MC_Kin
  Kout <- MC_Kout
  G <- MC_G
  NP <- MC_NP
  TD <- MC_TD
  Budget <- MC_Budget
  AgeMax <- MC_AgeMax
  Bound <- MC_Bound
  Mut <- MC_Mut
  AdvGD <- MC_AdvGD
  BlkTxs <- MC_BlkTxs
INVARIANTS
  TypeOK
  NoInvalidRelay
  InvOnce
  NoEcho
  ReqOnce
  NoFee
  OneInFlight
  HonestServes
  NoUnannouncedServe
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_TxRelay"
  BIN_TAG=""
elif [ "$CFG" = "Fuzz_TxRelayDoS" ]; then
  IS_DOS=1
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/TxRelayDoS.tla" "$O/fuzz_spec/TxRelayDoS.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_TxRelayDoS.tla" << 'EOF'
---- MODULE MC_Fuzz_TxRelayDoS ----
EXTENDS TxRelayDoS
MC_Mut == "none"
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_TxRelayDoS.cfg" << 'EOF'
SPECIFICATION Spec
CONSTANTS
  Mut <- MC_Mut
INVARIANTS
  TypeOK
  NoEchoToSender
  OrphanNotRelayed
  BoundedInvFlushed
  DisconnectClearsOrphan
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_TxRelayDoS"
  BIN_TAG="_dos"
else
  tlac_run_cfgs "$CFG"
  if grep -q '^EXTENDS TxRelayDoS' "$SPEC_DIR/$SPEC_MOD.tla"; then
    IS_DOS=1
  fi
fi

tlac_init_obj

if [ "$IS_DOS" = 1 ]; then
  HARNESS_SRC="$L/fuzz_tlac_dos.cpp"
else
  HARNESS_SRC="$L/fuzz_tlac.cpp"
  python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/txrelay_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
m_out = re.search(r'^MC_Out\s*==\s*\{(.*)\}', s, re.M)
pairs = re.findall(r'<<"([^"]+)",\s*"([^"]+)">>', m_out.group(1)) if m_out else []
m_txid = re.search(r'^MC_TxidL\s*==\s*\{(.*)\}', s, re.M)
txid_pairs = re.findall(r'<<"([^"]+)",\s*"([^"]+)">>', m_txid.group(1)) if m_txid else []
noban = 1 if re.search(r'^MC_NoBan\s*==\s*TRUE\b', s, re.M) else 0
m_g = re.search(r'^MC_G\s*==\s*(\d+)', s, re.M)
gval = int(m_g.group(1)) if m_g else 1
out = sys.stdout
out.write('\x23pragma once\n\x23include <set>\n\x23include <string>\n\x23include <utility>\n')
out.write(f'\x23define TXRELAY_NOBAN {noban}\n')
out.write(f'\x23define TXRELAY_G {gval}\n')
out.write('static inline std::set<std::pair<std::string, std::string>> txrelay_out_pairs() {\n')
out.write('    return {' + ', '.join('{"%s", "%s"}' % (a, b) for a, b in pairs) + '};\n}\n')
out.write('static inline std::set<std::pair<std::string, std::string>> txrelay_txid_pairs() {\n')
out.write('    return {' + ', '.join('{"%s", "%s"}' % (a, b) for a, b in txid_pairs) + '};\n}\n')
PY
fi

TLAC_SAN_EXTRA_SRCS=(net_processing.cpp txmempool.cpp node/txdownloadman_impl.cpp txrequest.cpp)
tlac_use_node_libs

tlac_fuzz_build
