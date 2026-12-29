#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=chain
TLAC_DEFAULT_CFG=b3e2_rs_smallfork
tlac_fuzz_init

tlac_run_cfgs link
[ "$CFG" = "b3e2_rs_smallfork" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

DEFS=$(python3 -I - "$SPEC_DIR/$CFG.cfg" "$SPEC_DIR/MCChainSelect.tla" "$SPEC_DIR/MCChainSelectLink.tla" << 'PY'
import re, sys
cfg = open(sys.argv[1]).read()
if re.search(r'\bSPECIFICATION\s+SpecPrune\b', cfg):
    mode_s = re.search(r'\bMode\s*=\s*"(\w+)"', cfg).group(1)
    mode_i = {'empty': 1, 'lockdisc': 2, 'auto': 3, 'interleave': 4}[mode_s]
    print(f'-DCHAIN_PRUNE_SPEC=1 -DCHAIN_PRUNE_MODE={mode_i} -DCHAIN_N=1 -DCHAIN_PAR_INIT={{-1}} '
          f'-DCHAIN_CW_INIT={{1}} -DCHAIN_BAD_MASK=0 -DCHAIN_EARLY_MASK=0 -DCHAIN_DISK=0 '
          f'-DCHAIN_PRUNE=1 -DCHAIN_ALLOC_ORD=0 -DCHAIN_TIP_FAIL=0 -DCHAIN_SOFTFORK=0 -DCHAIN_SF_VIOL_MASK=0 '
          f'-DCHAIN_BIP9=0 -DCHAIN_VB_SIG_MASK=0 -DCHAIN_VB_PERIOD=1 -DCHAIN_VB_THRESHOLD=1')
    sys.exit(0)
tla = open(sys.argv[2]).read() + '\n' + open(sys.argv[3]).read()
n = int(re.search(r'\bN\s*=\s*(\d+)', cfg).group(1))
par_name = re.search(r'\bPar\s*<-\s*(\w+)', cfg).group(1)
w_name = re.search(r'\bW\s*<-\s*(\w+)', cfg).group(1)
def parse_fn(name):
    m = re.search(name + r'\s*==\s*\[b\s*\\in\s*0\.\.(\d+)\s*\|->\s*(.*?)\]\s*\n', tla)
    body = m.group(2).strip()
    if body == '1':
        return [1] * n
    if body == 'b - 1':
        return [b - 1 for b in range(n)]
    if body.startswith('CASE '):
        body = body[5:]
        vals = {int(b): int(v) for b, v in re.findall(r'b\s*=\s*(\d+)\s*->\s*(-?\d+)', body)}
        for b in range(n):
            if b not in vals:
                vals[b] = b - 1 if 'OTHER -> b - 1' in body else 1
        return [vals[b] for b in range(n)]
    if body.startswith('IF '):
        m2 = re.match(r'IF b = (\d+) THEN (\d+) ELSE (\d+)', body)
        return [int(m2.group(2)) if b == int(m2.group(1)) else int(m2.group(3)) for b in range(n)]
    raise SystemExit('cannot parse ' + name + ': ' + body)
par = parse_fn(par_name)
w = parse_fn(w_name)
cw = [0] * n
for _ in range(n):
    for b in range(n):
        cw[b] = w[b] if par[b] < 0 else cw[par[b]] + w[b]
def parse_set(name):
    m = re.search(r'\b' + name + r'\s*=\s*\{([^}]*)\}', cfg)
    mask = 0
    for tok in m.group(1).split(','):
        tok = tok.strip()
        if tok:
            mask |= 1 << int(tok)
    return mask
bad = parse_set('Bad')
early = parse_set('EarlyBad')
disk = 1 if int(re.search(r'\bMaxRestart\s*=\s*(\d+)', cfg).group(1)) > 0 else 0
prune = 1 if int(re.search(r'\bMaxPrune\s*=\s*(\d+)', cfg).group(1)) > 0 else 0
alloc_ord = 1 if re.search(r'\bAllocOrdOn\s*=\s*TRUE\b', cfg) else 0
tip_fail = 1 if int(re.search(r'\bMaxSysErr\s*=\s*(\d+)', cfg).group(1)) > 0 else 0
sf_on = 1 if re.search(r'\bSoftForkOn\s*=\s*TRUE\b', cfg) else 0
sf_viol = parse_set('SFViolators') if re.search(r'\bSFViolators\s*=', cfg) else 0
bip9 = 1 if (sf_on == 1 and sf_viol == 0) else 0
vb_sig = parse_set('VBSignal') if re.search(r'\bVBSignal\s*=', cfg) else 0
vb_per_m = re.search(r'\bVBPeriod\s*=\s*(\d+)', cfg)
vb_per = int(vb_per_m.group(1)) if vb_per_m else 1
vb_thr_m = re.search(r'\bVBThreshold\s*=\s*(\d+)', cfg)
vb_thr = int(vb_thr_m.group(1)) if vb_thr_m else 1
print(f'-DCHAIN_PRUNE_SPEC=0 -DCHAIN_PRUNE_MODE=0 -DCHAIN_N={n} -DCHAIN_PAR_INIT={{{",".join(map(str, par))}}} '
      f'-DCHAIN_CW_INIT={{{",".join(map(str, cw))}}} -DCHAIN_BAD_MASK={bad} -DCHAIN_EARLY_MASK={early} '
      f'-DCHAIN_DISK={disk} -DCHAIN_PRUNE={prune} -DCHAIN_ALLOC_ORD={alloc_ord} -DCHAIN_TIP_FAIL={tip_fail} '
      f'-DCHAIN_SOFTFORK={sf_on} -DCHAIN_SF_VIOL_MASK={sf_viol} -DCHAIN_BIP9={bip9} '
      f'-DCHAIN_VB_SIG_MASK={vb_sig} -DCHAIN_VB_PERIOD={vb_per} -DCHAIN_VB_THRESHOLD={vb_thr}')
PY
)
read -ra chain_defs <<< "$DEFS"
TLAC_HARNESS_CFLAGS=("${chain_defs[@]}")
TLAC_EXTRA_SRCS_ENV_VARS=(CHAINSELECT_EXTRA_SRCS)
if [ "$FUZZ_MODE" = cov ]; then
  TLAC_SAN_EXTRA_SRCS=(validation.cpp node/blockstorage.cpp txdb.cpp)
else
  TLAC_SAN_EXTRA_SRCS=(validation.cpp node/blockstorage.cpp txdb.cpp coins.cpp)
fi
tlac_use_node_libs

tlac_fuzz_build
