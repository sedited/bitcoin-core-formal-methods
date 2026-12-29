#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/env.sh"
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=txdownload
TLAC_PREFIX=TXDL
TLAC_DEFAULT_CFG=Fuzz_TxDownload
tlac_fuzz_init

IS_DOS=0
if [ "$CFG" = "Fuzz_TxDownload" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/TxDownload.tla" "$O/fuzz_spec/TxDownload.tla"
  ln -sf "$L/../specs/TxDownloadLink.tla" "$O/fuzz_spec/TxDownloadLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_TxDownload.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
    Scenario = "orphan"
    HWtxidRelay = TRUE
    PrefH = FALSE
    PrefA = TRUE
    MaxT = 2
    Interval = 30
    Slots = 3
    AdvBudget = 2
    AdvUnbounded = FALSE
    WtxidOrphanQueryOn = TRUE
    NoWitnessTxidRejectOn = TRUE
    KeepCompletedOn = TRUE
    MarkKeptOn = TRUE
    LateAnnouncerOn = FALSE
    EvictOn = FALSE
    EvictMovesOn = TRUE
    ReqExclusiveOn = TRUE
    MaxBlocks = 1
    BlockMarkOn = TRUE
    ValidityOn = TRUE
    BloomEvictOn = FALSE
    MaxBloomFP = 0
    HDiscOn = FALSE
    UnsolicitedNFOn = FALSE
    LocalOn = FALSE
    MaxPeerAnn = 5000
    Mut = "none"
    HFirst = {"tP", "wC"}
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="TxDownloadLink"
  CFG_NAME="Fuzz_TxDownload"
  BIN_TAG=""
elif [ "$CFG" = "Fuzz_TxRequestDoS" ]; then
  IS_DOS=1
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/TxRequestDoS.tla" "$O/fuzz_spec/TxRequestDoS.tla"
  ln -sf "$L/../specs/TxRequestDoSLink.tla" "$O/fuzz_spec/TxRequestDoSLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_TxRequestDoS.tla" << 'EOF'
---- MODULE MC_Fuzz_TxRequestDoS ----
EXTENDS TxRequestDoSLink, TLC
MC_Peers == {"a1", "a2", "h"}
MC_Pref == {"a1", "a2", "h"}
MC_RelayPerm == {}
MC_TxidOnly == {}
MC_Rank == ("a1" :> 3 @@ "a2" :> 2 @@ "h" :> 1)
MC_CapAnn == 5000
MC_CapIF == 100
MC_Mut == "none"
FillAnn_a1 == TRUE /\ LinkFillAnn("a1")
Overload_a1 == TRUE /\ LinkOverload("a1")
Announce_a1 == TRUE /\ LinkAnnounce("a1")
Request_a1 == TRUE /\ LinkRequest("a1")
NotFound_a1 == TRUE /\ LinkNotFound("a1")
Disconnect_a1 == TRUE /\ LinkDisconnect("a1")
FillAnn_a2 == TRUE /\ LinkFillAnn("a2")
Overload_a2 == TRUE /\ LinkOverload("a2")
Announce_a2 == TRUE /\ LinkAnnounce("a2")
Request_a2 == TRUE /\ LinkRequest("a2")
NotFound_a2 == TRUE /\ LinkNotFound("a2")
Disconnect_a2 == TRUE /\ LinkDisconnect("a2")
FillAnn_h == TRUE /\ LinkFillAnn("h")
Overload_h == TRUE /\ LinkOverload("h")
Announce_h == TRUE /\ LinkAnnounce("h")
Request_h == TRUE /\ LinkRequest("h")
NotFound_h == TRUE /\ LinkNotFound("h")
Disconnect_h == TRUE /\ LinkDisconnect("h")
LinkNext == LinkAdvanceSmall \/ LinkExpire \/ FillAnn_a1 \/ Overload_a1 \/ Announce_a1 \/ Request_a1 \/ NotFound_a1 \/ Disconnect_a1 \/ FillAnn_a2 \/ Overload_a2 \/ Announce_a2 \/ Request_a2 \/ NotFound_a2 \/ Disconnect_a2 \/ FillAnn_h \/ Overload_h \/ Announce_h \/ Request_h \/ NotFound_h \/ Disconnect_h
LinkSpec == LinkInit /\ [][LinkNext]_linkVars
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_TxRequestDoS.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  Peers <- MC_Peers
  Pref <- MC_Pref
  RelayPerm <- MC_RelayPerm
  TxidOnly <- MC_TxidOnly
  Rank <- MC_Rank
  CapAnn <- MC_CapAnn
  CapIF <- MC_CapIF
  Mut <- MC_Mut
INVARIANTS
  LinkTypeOK
  PerPeerAnnCap
  GlobalAnnBound
  DisconnectFreesAll
  SingleInFlight
  NoOnlyCompleted
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_TxRequestDoS"
  CFG_NAME="Fuzz_TxRequestDoS"
  BIN_TAG="_dos"
else
  tlac_run_cfgs "$CFG"
  META="$ROOT/tools/check/cfgmeta.py"
  MOD=$(python3 -I "$META" "$L/../specs" "$CFG" module)
  if [ "$MOD" = TxRequestDoSLink ]; then
    IS_DOS=1
  elif [ "$MOD" = TxRequestDoS ]; then
    IS_DOS=1
    SPEC_DIR="$O/bfs_spec_${CFG}"
    mkdir -p "$SPEC_DIR"
    ln -sf "$L/../specs/TxRequestDoS.tla" "$SPEC_DIR/TxRequestDoS.tla"
    ln -sf "$L/../specs/TxRequestDoSLink.tla" "$SPEC_DIR/TxRequestDoSLink.tla"
    python3 -I - "$L/../specs/MC_$CFG.tla" "$L/../specs/$CFG.cfg" "$SPEC_DIR/MC_$CFG.tla.tmp.$$" "$SPEC_DIR/$CFG.cfg.tmp.$$" << 'PY'
import re, sys
tla = open(sys.argv[1]).read()
cfg = open(sys.argv[2]).read()
tla = re.sub(r'^EXTENDS\s+TxRequestDoS\b', 'EXTENDS TxRequestDoSLink', tla, count=1, flags=re.M)
if 'LinkSpec ==' not in tla:
    m = re.search(r'^MC_Peers\s*==\s*\{(.*)\}', tla, re.M)
    peers = re.findall(r'"([^"]+)"', m.group(1)) if m else []
    extra = []
    acts = ['LinkAdvanceSmall', 'LinkExpire']
    for p in peers:
        for op in ['FillAnn', 'Overload', 'Announce', 'Request', 'NotFound', 'Disconnect']:
            extra.append(f'{op}_{p} == TRUE /\\ Link{op}("{p}")')
            acts.append(f'{op}_{p}')
    extra.append('LinkNext == ' + ' \\/ '.join(acts))
    extra.append('LinkSpec == LinkInit /\\ [][LinkNext]_linkVars')
    tla = re.sub(r'^====\s*$', '\n'.join(extra) + '\n====\n', tla, count=1, flags=re.M)
cfg = re.sub(r'^SPECIFICATION\s+Spec\b', 'SPECIFICATION LinkSpec', cfg, flags=re.M)
cfg = re.sub(r'^(\s+)TypeOK\b', r'\1LinkTypeOK', cfg, flags=re.M)
open(sys.argv[3], 'w').write(tla)
open(sys.argv[4], 'w').write(cfg)
PY
    tlac_write_if_changed "$SPEC_DIR/MC_$CFG.tla" "$SPEC_DIR/MC_$CFG.tla.tmp.$$"
    tlac_write_if_changed "$SPEC_DIR/$CFG.cfg" "$SPEC_DIR/$CFG.cfg.tmp.$$"
  else
    IS_DOS=0
    SPEC_DIR="$O/bfs_spec_${CFG}"
    mkdir -p "$SPEC_DIR"
    ln -sf "$L/../specs/TxDownload.tla" "$SPEC_DIR/TxDownload.tla"
    ln -sf "$L/../specs/TxDownloadLink.tla" "$SPEC_DIR/TxDownloadLink.tla"
    awk '
      /^INVARIANTS[[:space:]]*$/ { skip=1; next }
      skip && /^[[:space:]]/ { next }
      { skip=0; print }
    ' "$L/../specs/$CFG.cfg" | tlac_write_if_changed "$SPEC_DIR/$CFG.cfg"
    SPEC_MOD="TxDownloadLink"
  fi
fi

tlac_init_obj

if [ "$IS_DOS" = 1 ]; then
  HARNESS_SRC="$L/fuzz_tlac_dos.cpp"
  python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/txreq_dos_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
def grab_set(name):
    m = re.search(rf'^MC_{name}\s*==\s*\{{(.*)\}}', s, re.M)
    return re.findall(r'"([^"]+)"', m.group(1)) if m else []
m_rank = re.search(r'^MC_Rank\s*==\s*\((.*)\)', s, re.M)
rank = {k: int(v) for k, v in re.findall(r'"([^"]+)"\s*:>\s*(\d+)', m_rank.group(1))} if m_rank else {}
peers = sorted(grab_set('Peers'), key=lambda p: -rank.get(p, 0))
prefs = sorted(grab_set('Pref'))
relayp = sorted(grab_set('RelayPerm'))
txid_only = sorted(grab_set('TxidOnly'))
def vec(xs):
    return '{' + ', '.join(f'"{x}"' for x in xs) + '}'
out = sys.stdout
out.write('\x23pragma once\n\x23include <string>\n\x23include <vector>\n')
out.write(f'static inline std::vector<std::string> txreq_peers() {{ return {vec(peers)}; }}\n')
out.write(f'static inline std::vector<std::string> txreq_prefs() {{ return {vec(prefs)}; }}\n')
out.write(f'static inline std::vector<std::string> txreq_relayp() {{ return {vec(relayp)}; }}\n')
out.write(f'static inline std::vector<std::string> txreq_txid_only() {{ return {vec(txid_only)}; }}\n')
PY
else
  HARNESS_SRC="$L/fuzz_tlac.cpp"
  python3 -I - "$SPEC_DIR/$CFG_NAME.cfg" << 'PY' | tlac_write_if_changed "$OBJ/txdl_cfg.h"
import re, sys
s = open(sys.argv[1]).read()
c = {}
for line in s.splitlines():
    m = re.match(r'\s+(\w+)\s*=\s*(.*)$', line)
    if m:
        v = m.group(2).strip()
        c[m.group(1)] = 1 if v == 'TRUE' else 0 if v == 'FALSE' else int(v) if v.isdigit() else v.strip('"')
out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define TXDL_SCENARIO "{c.get("Scenario", "orphan")}"\n')
out.write(f'\x23define TXDL_HFIRST {c.get("HFirst", "{}")}\n')
out.write(f'\x23define TXDL_MAX_PEER_ANN {c.get("MaxPeerAnn", 5000)}\n')
out.write(f'\x23define TXDL_HWTXID {c.get("HWtxidRelay", 1)}\n')
out.write(f'\x23define TXDL_PREF_H {c.get("PrefH", 0)}\n')
out.write(f'\x23define TXDL_PREF_A {c.get("PrefA", 1)}\n')
out.write(f'\x23define TXDL_MAX_T {c.get("MaxT", 2)}\n')
out.write(f'\x23define TXDL_INTERVAL {c.get("Interval", 30)}\n')
out.write(f'\x23define TXDL_SLOTS {c.get("Slots", 3)}\n')
PY
fi

TLAC_SAN_EXTRA_SRCS=(node/txdownloadman_impl.cpp txrequest.cpp node/txorphanage.cpp)
tlac_use_node_libs
TLAC_SYS_LIBS=(-lsqlite3 -pthread)

tlac_fuzz_build
