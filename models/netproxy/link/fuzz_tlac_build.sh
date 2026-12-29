#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=netproxy
TLAC_DEFAULT_CFG=option_matrix
tlac_fuzz_init

tlac_run_cfgs "$CFG"
tlac_init_obj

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

TLAC_SAN_EXTRA_SRCS=(netaddress.cpp)
TLAC_EXTRA_SRCS_SKIP=(netbase.cpp)
TLAC_CUSTOM_SRCS=("$OBJ/netbase_wrap.cpp")
TLAC_CUSTOM_DEPS=("$NETBASE_SRC")
TLAC_ALLOW_MULTIDEF=1
tlac_use_node_libs

tlac_fuzz_build
