#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=privrelay
TLAC_DEFAULT_CFG=i2p_lifecycle_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

python3 -I - "$SPEC_DIR/$SPEC_MOD.tla" << 'PY' | tlac_write_if_changed "$OBJ/pr_cfg.h"
import re, sys

text = open(sys.argv[1]).read()
m_tx = re.search(r'^MC_PrivTxs == \{(.*)\}$', text, re.M)
m_pe = re.search(r'^MC_Peers == \{(.*)\}$', text, re.M)
ntxs = len([x for x in m_tx.group(1).split(',') if x.strip()])
npeers = len([x for x in m_pe.group(1).split(',') if x.strip()])
out = sys.stdout
out.write('\x23pragma once\n')
out.write(f'\x23define PR_NUM_TXS {ntxs}\n')
out.write(f'\x23define PR_NUM_PEERS {npeers}\n')
PY

NETBASE_SRC=$(tlac_src netbase.cpp)
{
  printf '\043include "%s"\n' "$NETBASE_SRC"
  cat << 'EOF'
void ResetNetbaseProxiesForHarness()
{
    LOCK(g_proxyinfo_mutex);
    for (int i = 0; i < NET_MAX; ++i) proxyInfo[i] = Proxy{};
    nameProxy = Proxy{};
}
EOF
} | tlac_write_if_changed "$OBJ/netbase_wrap.cpp"

TLAC_SAN_EXTRA_SRCS=(net.cpp private_broadcast.cpp i2p.cpp)
TLAC_EXTRA_SRCS_SKIP=(netbase.cpp net_processing.cpp)
TLAC_CUSTOM_SRCS=("$OBJ/netbase_wrap.cpp" "$L/fuzz_tlac_np.cpp")
TLAC_CUSTOM_DEPS=("$NETBASE_SRC" "$L/fuzz_tlac_np.h" "$(tlac_src net_processing.cpp)")
TLAC_HARNESS_DEPS=("$L/fuzz_tlac_np.h")
TLAC_ALLOW_MULTIDEF=1
tlac_use_node_libs

tlac_fuzz_build
