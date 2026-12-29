#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=blockdownload
TLAC_DEFAULT_CFG=Fuzz_BlockDownload
tlac_fuzz_init

if [ "$CFG" = "Fuzz_BlockDownload" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/BlockDownload.tla" "$O/fuzz_spec/BlockDownload.tla"
  ln -sf "$L/../specs/BlockDownloadLink.tla" "$O/fuzz_spec/BlockDownloadLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_BlockDownload.tla" << 'EOF'
---- MODULE MC_Fuzz_BlockDownload ----
EXTENDS BlockDownloadLink, TLC
MC_Peers == {"g1", "x1", "x2", "s1"}
MC_Good == {"g1"}
MC_Silent == {"s1"}
MC_Unready == {}
MC_Best == ("g1" :> 0 @@ "x1" :> 0 @@ "x2" :> 0 @@ "s1" :> 20)
MC_Has == ("g1" :> 20 @@ "x1" :> 20 @@ "x2" :> 20 @@ "s1" :> 20)
MC_N == 20
MC_W == 20
MC_PerPeer == 16
MC_MaxPar == 3
MC_NearTip == TRUE
MC_MaxDirect == 12
MC_MaxCmpct == 0
MC_MaxUnsol == 8
MC_MaxAnn == 12
MC_MaxReject == 0
MC_MaxInv == 0
MC_Ghosts == FALSE
MC_FetchOn == TRUE
MC_FixFetchRollback == FALSE
MC_MutNoFinalize == FALSE
MC_MutNoInFlightCheck == FALSE
MC_MutNoHaveCheck == FALSE
MC_MutNoWindow == FALSE
MC_MutNoStallReset == FALSE
MC_MutNoDlTimeout == FALSE
MC_MutNoRemoveAll == FALSE
MC_MutWrongStaller == FALSE
MC_MutKeepQueue == FALSE
MC_MutNoPerPeer == FALSE
MC_MutNoParLimit == FALSE
MC_MutLagWindow == FALSE
MC_MutFetchNoConn == FALSE
MC_MutAnnNoDirect == FALSE
MC_MutNoResolveUnk == FALSE
MC_MutFetchFail == FALSE

FuzzNext ==
    \E p \in Peers :
        \/ DoRequest(p) \/ DoLeave(p) \/ DoDlTimeout(p) \/ DoStallTimeout(p)
        \/ \E b \in Blocks : \/ DoDeliver(p, b) \/ DoUnsolicited(p, b) \/ DoDirectFetch(p, b)
                             \/ DoFetchBlock(p, b) \/ DoAnnounce(p, b)

FuzzSpec == LinkInit /\ [][FuzzNext]_linkVars
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_BlockDownload.cfg" << 'EOF'
SPECIFICATION FuzzSpec
CONSTANTS
  Peers <- MC_Peers
  Good <- MC_Good
  Silent <- MC_Silent
  Unready <- MC_Unready
  Best <- MC_Best
  Has <- MC_Has
  N <- MC_N
  W <- MC_W
  PerPeer <- MC_PerPeer
  MaxPar <- MC_MaxPar
  NearTip <- MC_NearTip
  MaxDirect <- MC_MaxDirect
  MaxCmpct <- MC_MaxCmpct
  MaxUnsol <- MC_MaxUnsol
  MaxAnn <- MC_MaxAnn
  MaxReject <- MC_MaxReject
  MaxInv <- MC_MaxInv
  Ghosts <- MC_Ghosts
  FetchOn <- MC_FetchOn
  FixFetchRollback <- MC_FixFetchRollback
  MutNoFinalize <- MC_MutNoFinalize
  MutNoInFlightCheck <- MC_MutNoInFlightCheck
  MutNoHaveCheck <- MC_MutNoHaveCheck
  MutNoWindow <- MC_MutNoWindow
  MutNoStallReset <- MC_MutNoStallReset
  MutNoDlTimeout <- MC_MutNoDlTimeout
  MutNoRemoveAll <- MC_MutNoRemoveAll
  MutWrongStaller <- MC_MutWrongStaller
  MutKeepQueue <- MC_MutKeepQueue
  MutNoPerPeer <- MC_MutNoPerPeer
  MutNoParLimit <- MC_MutNoParLimit
  MutLagWindow <- MC_MutLagWindow
  MutFetchNoConn <- MC_MutFetchNoConn
  MutAnnNoDirect <- MC_MutAnnNoDirect
  MutNoResolveUnk <- MC_MutNoResolveUnk
  MutFetchFail <- MC_MutFetchFail
INVARIANTS
  TypeOK
  InFlightConnected
  CountsMatch
  ParLimit
  NoHaveInFlight
  StallJustified
  BestKnown
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_BlockDownload"
  BIN_TAG=""
else
  tlac_run_cfgs link linkcal
fi

tlac_init_obj
python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/blockdownload_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
n_val = int(re.search(r'^MC_N\s*==\s*(\d+)', s, re.M).group(1))
w_val = int(re.search(r'^MC_W\s*==\s*(\d+)', s, re.M).group(1))
near = 1 if re.search(r'^MC_NearTip\s*==\s*TRUE\b', s, re.M) else 0
m_cmpct = re.search(r'^MC_MaxCmpct\s*==\s*(\d+)', s, re.M)
max_cmpct = int(m_cmpct.group(1)) if m_cmpct else 0
m_rej = re.search(r'^MC_MaxReject\s*==\s*(\d+)', s, re.M)
max_rej = int(m_rej.group(1)) if m_rej else 0
m_good = re.search(r'^MC_Good\s*==\s*\{([^}]*)\}', s, re.M)
good = re.findall(r'"([^"]+)"', m_good.group(1)) if m_good else []
m_unready = re.search(r'^MC_Unready\s*==\s*\{([^}]*)\}', s, re.M)
unready = re.findall(r'"([^"]+)"', m_unready.group(1)) if m_unready else []
m_best = re.search(r'^MC_Best\s*==\s*\(([^)]*)\)', s, re.M)
best = dict((k, int(v)) for k, v in re.findall(r'"([^"]+)"\s*:>\s*(\d+)', m_best.group(1))) if m_best else {}
m_has = re.search(r'^MC_Has\s*==\s*\(([^)]*)\)', s, re.M)
has_m = dict((k, int(v)) for k, v in re.findall(r'"([^"]+)"\s*:>\s*(\d+)', m_has.group(1))) if m_has else {}
peers = sorted(best.keys())
out = sys.stdout
out.write('\x23pragma once\n\x23include <map>\n\x23include <set>\n\x23include <string>\n\x23include <utility>\n\x23include <vector>\n')
out.write(f'\x23define BD_N_BLOCKS {n_val}\n')
out.write(f'\x23define BD_W_WINDOW {w_val}\n')
out.write(f'\x23define BD_NEAR_TIP {near}\n')
out.write(f'\x23define BD_MAX_CMPCT {max_cmpct}\n')
out.write(f'\x23define BD_MAX_REJECT {max_rej}\n')
out.write('static inline std::vector<std::pair<std::string, int>> bd_peer_cfg() {\n    return {' +
          ', '.join('{"%s", %d}' % (p, best[p]) for p in peers) + '};\n}\n')
out.write('static inline std::set<std::string> bd_good_peers() {\n    return {' +
          ', '.join('"%s"' % p for p in sorted(good)) + '};\n}\n')
out.write('static inline std::set<std::string> bd_unready_peers() {\n    return {' +
          ', '.join('"%s"' % p for p in sorted(unready)) + '};\n}\n')
out.write('static inline std::map<std::string, int> bd_has_map() {\n    return {' +
          ', '.join('{"%s", %d}' % (p, has_m.get(p, n_val)) for p in peers) + '};\n}\n')
PY

TLAC_SAN_EXTRA_SRCS=()
TLAC_EXTRA_SRCS_SKIP=(net_processing.cpp)
TLAC_CUSTOM_SRCS=("$L/fuzz_tlac_np.cpp")
TLAC_CUSTOM_DEPS=("$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)")
TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
tlac_use_node_libs

tlac_fuzz_build
