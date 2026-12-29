#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=mempool
TLAC_DEFAULT_CFG=Fuzz_Mempool
tlac_fuzz_init

if [ "$CFG" = "Fuzz_Mempool" ]; then
  mkdir -p "$O/fuzz_spec"
  ln -sf "$L/../specs/ClusterMempool.tla" "$O/fuzz_spec/ClusterMempool.tla"
  ln -sf "$L/../specs/MempoolLink.tla" "$O/fuzz_spec/MempoolLink.tla"
  tlac_write_if_changed "$O/fuzz_spec/MC_Fuzz_Mempool.tla" << 'EOF'
---- MODULE MC_Fuzz_Mempool ----
EXTENDS MempoolLink
TxsMC == 1..9
InMC == [t \in 1..9 |-> CASE t = 1 -> {"g1"} [] t = 2 -> {"o1"} [] t = 3 -> {"p1"} [] t = 4 -> {"o1"}
                          [] t = 5 -> {"g1"} [] t = 6 -> {"g2"} [] t = 7 -> {"o6", "u6"} [] t = 8 -> {"g3"}
                          [] t = 9 -> {"o6"}]
OutMC == [t \in 1..9 |-> CASE t = 1 -> {"o1", "p1"} [] t = 2 -> {"o2"} [] t = 3 -> {"o3"} [] t = 4 -> {"o4"}
                           [] t = 5 -> {"o5"} [] t = 6 -> {"o6", "u6"} [] t = 7 -> {"o7"} [] t = 8 -> {"o8"}
                           [] t = 9 -> {"o9"}]
GenesisMC == {"g1", "g2", "g3"}
BlocksMC == 0..2
ParMC == [b \in 0..2 |-> CASE b = 0 -> -1 [] b = 1 -> 0 [] b = 2 -> 0]
BTxMC == [b \in 0..2 |-> CASE b = 0 -> <<>> [] b = 1 -> <<1>> [] b = 2 -> <<5>>]
PackagesMC == {<<1, 2>>, <<6, 7>>, <<6, 9>>}
FeeF == [t \in 1..9 |-> CASE t = 1 -> 1 [] t = 2 -> 1 [] t = 3 -> 3 [] t = 4 -> 3
                          [] t = 5 -> 3 [] t = 6 -> 0 [] t = 7 -> 3 [] t = 8 -> 2 [] t = 9 -> 5]
SizeF == [t \in 1..9 |-> CASE t = 4 -> 2 [] t = 5 -> 2 [] OTHER -> 1]
TrucF == {1, 2, 3, 4}
DustF == {"u6"}
RankF == [t \in 1..9 |-> CASE t = 1 -> 5 [] t = 2 -> 3 [] t = 3 -> 9 [] t = 4 -> 8 [] t = 5 -> 4 [] t = 6 -> 6 [] t = 7 -> 7 [] t = 8 -> 2 [] t = 9 -> 1]
====
EOF
  tlac_write_if_changed "$O/fuzz_spec/Fuzz_Mempool.cfg" << 'EOF'
SPECIFICATION LinkSpec
CONSTANTS
  Txs <- TxsMC
  In <- InMC
  Out <- OutMC
  Genesis <- GenesisMC
  Blocks <- BlocksMC
  Par <- ParMC
  BTx <- BTxMC
  Packages <- PackagesMC
  NonFinal = {8}
  NonFinalAt = {0}
  MaxCluster = 3
  MaxPool = 9
  MaxDQ = 4
  MaxOps = 50
  MaxReorg = 8
  MaxPrio = 4
  Cal = "none"
  Fee <- FeeF
  Size <- SizeF
  Truc <- TrucF
  Dust <- DustF
  Rank <- RankF
  FeeMode = TRUE
  MinRelay = 1
  Incr = 1
  RateDen = 2
  MaxConfl = 100
  MaxBytes = 4
  TrucMax = 16
  TrucChildMax = 1
  Decay = TRUE
  ExpiryOn = TRUE
  TrackReasons = FALSE
  AllowNoReadd = FALSE
INVARIANTS
  TypeOK
  NoOrphans
  NoConflicts
  NotConfirmed
  DepsComplete
  DepsSound
  NotOversized
  DQEmpty
  FeesMatch
  NoFlags
  RmReorgInputs
CHECK_DEADLOCK FALSE
EOF
  SPEC_DIR="$O/fuzz_spec"
  SPEC_MOD="MC_Fuzz_Mempool"
  MC_TLA="$SPEC_DIR/MC_Fuzz_Mempool.tla"
  CFG_FILE="$SPEC_DIR/Fuzz_Mempool.cfg"
  BIN_TAG=""
else
  tlac_run_cfgs link
  SPEC_MOD=$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$SPEC_DIR" "$CFG" module)
  [ -n "$SPEC_MOD" ] || { echo "unknown mempool cfg: $CFG" >&2; exit 2; }
  MC_TLA="$SPEC_DIR/${SPEC_MOD/MempoolLink/ClusterMempool}.tla"
  CFG_FILE="$SPEC_DIR/$CFG.cfg"
fi

tlac_init_obj
python3 -I - "$MC_TLA" "$CFG_FILE" "$L/.." "$CFG" << 'PY' | tlac_write_if_changed "$OBJ/mempool_cfg.h"
import re, sys, os
mc_path, cfg_path, mdir, cfg_name = sys.argv[1:5]
vsize = 600
seq_map = {}
if cfg_name != 'Fuzz_Mempool':
    sys.path.insert(0, mdir)
    import cfgs as _cfgs
    for _r in _cfgs.ROUNDS.values():
        if cfg_name in _r:
            vsize = int(_r[cfg_name].get('vsize', 600))
            seq_map = {int(k): int(v) for k, v in _r[cfg_name].get('seq', {}).items()}
            break
text = open(mc_path).read()

def body(name):
    m = re.search(r'^' + name + r' == (.*?)(?=\n[A-Za-z]\w* ==|\n=+)', text, re.S | re.M)
    return m.group(1) if m else None

def tx_map(name, n):
    b = body(name)
    if b is None:
        return None
    other = re.search(r'OTHER -> (-?\d+)', b) or re.search(r'\|-> (-?\d+)\]', b)
    out = {t: int(other.group(1)) if other else 0 for t in range(1, n + 1)}
    out.update({int(t): int(v) for t, v in re.findall(r't = (\d+) -> (-?\d+)', b)})
    return out

ins = {int(t): sorted(x.strip().strip('"') for x in v.split(',') if x.strip())
       for t, v in re.findall(r't = (\d+) -> \{([^}]*)\}', body('InMC'))}
ob = body('OutMC')
if '{CASE' in ob:
    outs = {int(t): [v] for t, v in re.findall(r't = (\d+) -> "([^"]*)"', ob)}
else:
    outs = {int(t): sorted((x.strip().strip('"') for x in v.split(',')), key=lambda n: (n[0] != 'o', n))
            for t, v in re.findall(r't = (\d+) -> \{([^}]*)\}', ob)}
n = len(ins)

cfg_txt = open(cfg_path).read()

def find_name(prefix):
    m = re.search(r'^\s*%s\s*<-\s*(\w+)' % prefix, cfg_txt, re.M)
    return m.group(1) if m else 'none'

fees = tx_map(find_name('Fee'), n) or {t: 1 for t in range(1, n + 1)}
sizes = tx_map(find_name('Size'), n) or {t: 1 for t in range(1, n + 1)}
truc = set(int(x) for x in re.findall(r'\d+', body(find_name('Truc')) or ''))
dust = sorted(set(re.findall(r'"([^"]*)"', body(find_name('Dust')) or '')))
par = {int(b): int(p) for b, p in re.findall(r'b = (\d+) -> (-?\d+)', body('ParMC'))}
btx = {int(b): [int(x) for x in v.split(',') if x.strip()]
       for b, v in re.findall(r'b = (\d+) -> <<([^>]*)>>', body('BTxMC'))}

def cfg_int(k, d=0):
    m = re.search(r'^\s*' + k + r'\s*=\s*(-?\d+)', cfg_txt, re.M)
    return int(m.group(1)) if m else d
def cfg_bool(k, d=False):
    m = re.search(r'^\s*' + k + r'\s*=\s*(TRUE|FALSE)', cfg_txt, re.M)
    return (m.group(1) == 'TRUE') if m else d
m_nf = re.search(r'^\s*NonFinal\s*=\s*\{([^}]*)\}', cfg_txt, re.M)
nonfinal = set(int(x) for x in re.findall(r'\d+', m_nf.group(1))) if m_nf else set()

feemode = cfg_bool('FeeMode', False)
max_cluster = cfg_int('MaxCluster', 6)
max_pool = cfg_int('MaxPool', n)
pool_count = max_pool if max_pool < n else 0
max_bytes = cfg_int('MaxBytes', 0)
decay_mode = cfg_bool('Decay', False)
expiry_on = cfg_bool('ExpiryOn', False)
track_reasons = cfg_bool('TrackReasons', False)
relay_num = cfg_int('MinRelay', 0)
incr_num = cfg_int('Incr', 0)
rate_den = cfg_int('RateDen', 1)
kvb = 6000
kfee = kvb * vsize // 1000
relay_str = '%.8f' % ((relay_num * kvb // rate_den) / 1e8) if feemode else '0'
incr_str = '%.8f' % ((incr_num * kvb // rate_den) / 1e8) if feemode else '0'

out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define MEMPOOL_N_TXS {n}\n')
out.write(f'\x23define MEMPOOL_VSIZE {vsize}\n')
out.write(f'\x23define MEMPOOL_KFEE {kfee}\n')
out.write(f'\x23define MEMPOOL_FEE_MODE {1 if feemode else 0}\n')
out.write(f'\x23define MEMPOOL_MAX_CLUSTER {max_cluster}\n')
out.write(f'\x23define MEMPOOL_MAX_POOL {pool_count}\n')
out.write(f'\x23define MEMPOOL_MAX_BYTES {max_bytes}\n')
out.write(f'\x23define MEMPOOL_DECAY_MODE {1 if decay_mode else 0}\n')
out.write(f'\x23define MEMPOOL_EXPIRY_ON {1 if expiry_on else 0}\n')
out.write(f'\x23define MEMPOOL_TRACK_REASONS {1 if track_reasons else 0}\n')
out.write(f'\x23define MEMPOOL_RELAY_STR "{relay_str}"\n')
out.write(f'\x23define MEMPOOL_INCR_STR "{incr_str}"\n')
out.write('template <typename TMap, typename BMap, typename DSet>\n')
out.write('static inline void mempool_load_cfg(TMap& txs, BMap& blks, DSet& dust) {\n')
for t in sorted(ins):
    nf = 'true' if t in nonfinal else 'false'
    ins_s = ', '.join('"%s"' % x for x in ins[t])
    outs_s = ', '.join('"%s"' % x for x in outs[t])
    ver = 3 if t in truc else 2
    seq = seq_map.get(t, 0xfffffffd)
    out.write(f'    txs[{t}] = {{{nf}, {{{ins_s}}}, {{{outs_s}}}, {fees[t]}, {sizes[t]}, {ver}, {seq}U, nullptr}};\n')
for b in sorted(par):
    if b == 0:
        continue
    bt_s = ', '.join(str(x) for x in btx.get(b, []))
    out.write(f'    blks[{b}] = {{{par[b]}, {{{bt_s}}}}};\n')
for d in dust:
    out.write(f'    dust.insert("{d}");\n')
out.write('}\n')
PY

if [ "$FUZZ_MODE" = san ]; then
  TLAC_SAN_EXTRA_SRCS=(
    policy/rbf.cpp
    policy/truc_policy.cpp
    policy/ephemeral_policy.cpp
    util/feefrac.cpp
    kernel/disconnected_transactions.cpp
  )
fi
tlac_use_node_libs

tlac_fuzz_build
