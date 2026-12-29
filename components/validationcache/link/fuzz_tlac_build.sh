#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=validationcache
TLAC_DEFAULT_CFG=flag_change_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"
[ "$CFG" = "flag_change_core" ] && [ "$FUZZ_MODE" != bfs ] && BIN_TAG=""

UNION_VAL=0
if grep -q 'MC_Mode == "union"' "$SPEC_DIR/$SPEC_MOD.tla"; then
  UNION_VAL=1
fi

TLAC_HARNESS_CFLAGS=("-DVALCACHE_UNION=$UNION_VAL")
TLAC_SAN_EXTRA_SRCS=(script/sigcache.cpp)
TLAC_WRAP_FLAGS=(
  -Wl,--wrap=_Z12VerifyScriptRK7CScriptS1_PK14CScriptWitness19script_verify_flagsRK20BaseSignatureCheckerP13ScriptError_t
  -Wl,--wrap=_ZNK34GenericTransactionSignatureCheckerI12CTransactionE19CheckECDSASignatureERKSt6vectorIhSaIhEES6_RK7CScript10SigVersion
  -Wl,--wrap=_ZNK7CPubKey6VerifyERK7uint256RKSt6vectorIhSaIhEE
)
tlac_use_node_libs

tlac_fuzz_build
