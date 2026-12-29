#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=addrrelay
TLAC_DEFAULT_CFG=Fuzz_AddrRelay
tlac_fuzz_init

if [ "$CFG" = "Fuzz_AddrRelay" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/AddrRelay.tla" "$O/fuzz_spec/AddrRelay.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_AddrRelay.tla" << 'EOF'
---- MODULE MC_Fuzz_AddrRelay ----
EXTENDS AddrRelay, TLC
MC_Nodes == {"n1", "n2", "n3"}
MC_Honest == {"n1", "n2"}
MC_Conns == {"c1", "c2"}
MC_From == ("c1" :> "n3" @@ "c2" :> "n1")
MC_To == ("c1" :> "n1" @@ "c2" :> "n2")
MC_Type == ("c1" :> "full" @@ "c2" :> "full")
MC_Addrs == {"s1", "s2", "x", "y"}
MC_Self == ("n1" :> "s1" @@ "n2" :> "s2" @@ "n3" :> "none")
MC_V2Only == {"s1"}
MC_StaleAddrs == {}
MC_V1Nodes == {}
MC_IBDNodes == {}
MC_InitAddrman == ("n1" :> {} @@ "n2" :> {} @@ "n3" :> {})
MC_K == 1000
MC_RelayMax == 10
MC_MaxAnn == 1
MC_MaxReann == 0
MC_MaxRefill == 2
MC_MaxAdvGet == 2
MC_MaxAdvAddr == 2
MC_TrackLink == TRUE
MC_TrackObs == FALSE
MC_MutGetaddrAll == FALSE
MC_MutNoBonus == FALSE
MC_MutNoOnce == FALSE
MC_MutAnswerOut == FALSE
MC_MutNoSetupCheck == FALSE
MC_MutNoCompat == FALSE
MC_MutNoCap == FALSE
MC_MutEagerRefill == FALSE
MC_MutInboundEager == FALSE
MC_MutGetaddrNoSetup == FALSE
MC_MutGetaddrEarly == FALSE
MC_MutNoFairFlush == FALSE
MC_MutFeelerRelay == FALSE
MC_MutSelfQueued == FALSE
MC_MutGetaddrSent == FALSE
MC_MutSelfNoCompat == FALSE
MC_MutNoRateLimit == FALSE
Recv_c1_o == TRUE /\ Recv(<<"c1", "o">>)
Announce_c1_o == TRUE /\ Announce(<<"c1", "o">>)
Flush_c1_o == TRUE /\ Flush(<<"c1", "o">>)
Refill_c1_o == TRUE /\ Refill(<<"c1", "o">>)
AdvSend_c1_o == TRUE /\ AdvSend(<<"c1", "o">>)
AdvRecv_c1_o == TRUE /\ AdvRecv(<<"c1", "o">>)
Recv_c1_i == TRUE /\ Recv(<<"c1", "i">>)
Announce_c1_i == TRUE /\ Announce(<<"c1", "i">>)
Flush_c1_i == TRUE /\ Flush(<<"c1", "i">>)
Refill_c1_i == TRUE /\ Refill(<<"c1", "i">>)
AdvSend_c1_i == TRUE /\ AdvSend(<<"c1", "i">>)
AdvRecv_c1_i == TRUE /\ AdvRecv(<<"c1", "i">>)
Recv_c2_o == TRUE /\ Recv(<<"c2", "o">>)
Announce_c2_o == TRUE /\ Announce(<<"c2", "o">>)
Flush_c2_o == TRUE /\ Flush(<<"c2", "o">>)
Refill_c2_o == TRUE /\ Refill(<<"c2", "o">>)
AdvSend_c2_o == TRUE /\ AdvSend(<<"c2", "o">>)
AdvRecv_c2_o == TRUE /\ AdvRecv(<<"c2", "o">>)
Recv_c2_i == TRUE /\ Recv(<<"c2", "i">>)
Announce_c2_i == TRUE /\ Announce(<<"c2", "i">>)
Flush_c2_i == TRUE /\ Flush(<<"c2", "i">>)
Refill_c2_i == TRUE /\ Refill(<<"c2", "i">>)
AdvSend_c2_i == TRUE /\ AdvSend(<<"c2", "i">>)
AdvRecv_c2_i == TRUE /\ AdvRecv(<<"c2", "i">>)
LinkNext == Recv_c1_o \/ Announce_c1_o \/ Flush_c1_o \/ Refill_c1_o \/ AdvSend_c1_o \/ AdvRecv_c1_o \/ Recv_c1_i \/ Announce_c1_i \/ Flush_c1_i \/ Refill_c1_i \/ AdvSend_c1_i \/ AdvRecv_c1_i \/ Recv_c2_o \/ Announce_c2_o \/ Flush_c2_o \/ Refill_c2_o \/ AdvSend_c2_o \/ AdvRecv_c2_o \/ Recv_c2_i \/ Announce_c2_i \/ Flush_c2_i \/ Refill_c2_i \/ AdvSend_c2_i \/ AdvRecv_c2_i
LinkSpec == Init /\ [][LinkNext]_vars
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_AddrRelay.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  Nodes <- MC_Nodes
  Honest <- MC_Honest
  Conns <- MC_Conns
  From <- MC_From
  To <- MC_To
  Type <- MC_Type
  Addrs <- MC_Addrs
  Self <- MC_Self
  V2Only <- MC_V2Only
  StaleAddrs <- MC_StaleAddrs
  V1Nodes <- MC_V1Nodes
  IBDNodes <- MC_IBDNodes
  InitAddrman <- MC_InitAddrman
  K <- MC_K
  RelayMax <- MC_RelayMax
  MaxAnn <- MC_MaxAnn
  MaxReann <- MC_MaxReann
  MaxRefill <- MC_MaxRefill
  MaxAdvGet <- MC_MaxAdvGet
  MaxAdvAddr <- MC_MaxAdvAddr
  TrackLink <- MC_TrackLink
  TrackObs <- MC_TrackObs
  MutGetaddrAll <- MC_MutGetaddrAll
  MutNoBonus <- MC_MutNoBonus
  MutNoOnce <- MC_MutNoOnce
  MutAnswerOut <- MC_MutAnswerOut
  MutNoSetupCheck <- MC_MutNoSetupCheck
  MutNoCompat <- MC_MutNoCompat
  MutNoCap <- MC_MutNoCap
  MutEagerRefill <- MC_MutEagerRefill
  MutInboundEager <- MC_MutInboundEager
  MutGetaddrNoSetup <- MC_MutGetaddrNoSetup
  MutGetaddrEarly <- MC_MutGetaddrEarly
  MutNoFairFlush <- MC_MutNoFairFlush
  MutFeelerRelay <- MC_MutFeelerRelay
  MutSelfQueued <- MC_MutSelfQueued
  MutGetaddrSent <- MC_MutGetaddrSent
  MutSelfNoCompat <- MC_MutSelfNoCompat
  MutNoRateLimit <- MC_MutNoRateLimit
INVARIANTS
  TypeOK
  BlockOnly
  NoBlackHole
  OneAnswer
  Format
  Tokens
  QueueCap
  NoHonestIgnored
  NoDroppedQueue
  NoRespLimited
  NoSelfLimited
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_AddrRelay"
  BIN_TAG=""
else
  tlac_run_cfgs link linkcal
fi

tlac_init_obj
python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PYEOF' | tlac_write_if_changed "$OBJ/cfg_topo.h"
import re, sys

mc = {}
for line in open(sys.argv[1]):
    m = re.match(r'MC_(\w+) == (.*)$', line.strip())
    if m:
        mc[m.group(1)] = m.group(2)

def parse_set(s):
    return sorted(re.findall(r'"([^"]+)"', s))

def parse_map(s):
    return dict(re.findall(r'"([^"]+)"\s*:>\s*"([^"]+)"', s))

nodes = parse_set(mc['Nodes'])
honest = set(parse_set(mc['Honest']))
v1 = set(parse_set(mc['V1Nodes']))
selfm = parse_map(mc['Self'])
addrs = parse_set(mc['Addrs'])
v2only = set(parse_set(mc['V2Only']))
stale = set(parse_set(mc['StaleAddrs']))
conns = parse_set(mc['Conns'])
frm = parse_map(mc['From'])
to = parse_map(mc['To'])
typ = parse_map(mc['Type'])

out = sys.stdout
out.write('\x23pragma once\n\x23include <cstddef>\n')
out.write('struct TopoAddr { const char* name; bool v2only; bool stale; };\n')
out.write('struct TopoNode { const char* name; const char* self_addr; bool honest; bool v1; };\n')
out.write('struct TopoConn { const char* name; const char* from; const char* to; const char* ctype; };\n')
out.write('static constexpr TopoAddr TOPO_ADDRS[] = {\n')
for a in addrs:
    out.write('  {"%s", %s, %s},\n' % (a, 'true' if a in v2only else 'false', 'true' if a in stale else 'false'))
out.write('};\nstatic constexpr size_t TOPO_ADDR_COUNT = %d;\n' % len(addrs))
out.write('static constexpr TopoNode TOPO_NODES[] = {\n')
for n in nodes:
    out.write('  {"%s", "%s", %s, %s},\n' % (n, selfm.get(n, 'none'), 'true' if n in honest else 'false', 'true' if n in v1 else 'false'))
out.write('};\nstatic constexpr size_t TOPO_NODE_COUNT = %d;\n' % len(nodes))
out.write('static constexpr TopoConn TOPO_CONNS[] = {\n')
for c in conns:
    out.write('  {"%s", "%s", "%s", "%s"},\n' % (c, frm[c], to[c], typ[c]))
out.write('};\nstatic constexpr size_t TOPO_CONN_COUNT = %d;\n' % len(conns))
seed = [(n, a) for n, body in re.findall(r'"([^"]+)"\s*:>\s*\{([^}]*)\}', mc['InitAddrman']) for a in parse_set(body)]
out.write('struct TopoSeed { const char* node; const char* addr; };\n')
out.write('static constexpr TopoSeed TOPO_SEED[] = {\n')
for n, a in seed:
    out.write('  {"%s", "%s"},\n' % (n, a))
out.write('  {"", ""},\n};\nstatic constexpr size_t TOPO_SEED_COUNT = %d;\n' % len(seed))
PYEOF

TLAC_SAN_EXTRA_SRCS=(net_processing.cpp)
TLAC_WRAP_FLAGS=(-Wl,--wrap=_ZN7AddrMan3AddERKSt6vectorI8CAddressSaIS1_EERK8CNetAddrNSt6chrono8durationIlSt5ratioILl1ELl1EEEE)
tlac_use_node_libs

tlac_fuzz_build
