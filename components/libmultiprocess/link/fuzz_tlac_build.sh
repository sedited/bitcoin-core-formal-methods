#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=libmultiprocess
TLAC_PREFIX=MP
TLAC_DEFAULT_CFG=loop_lifecycle_core
tlac_fuzz_init

tlac_run_cfgs

SPEC_MOD=$(python3 -I "$ROOT/tools/check/cfgmeta.py" "$SPEC_DIR" "$CFG" module)

if [ "$SPEC_MOD" = MpThreadMap ]; then
  HARNESS_SRC="$L/fuzz_tlac_tmap.cpp"
else
  HARNESS_SRC="$L/fuzz_tlac_loop.cpp"
  OWNS=1
  if grep -q 'ImplOwnsClient = FALSE' "$SPEC_DIR/$CFG_NAME.cfg"; then
    OWNS=0
  fi
  TLAC_HARNESS_CFLAGS=("-DMP_IMPL_OWNS_CLIENT=$OWNS")
fi

TLAC_SAN_EXTRA_SRCS=(ipc/libmultiprocess/src/mp/proxy.cpp)
TLAC_NO_DEFAULT_CFLAGS=1
TLAC_CFLAGS=(
  -DKJ_USE_FIBERS
  -DBOOST_MULTI_INDEX_DISABLE_SERIALIZATION
  -DBOOST_NO_CXX98_FUNCTION_BASE
  "-I$T/ipc/libmultiprocess/include"
  "-I$T"
  "-I$B/src/ipc/libmultiprocess/include"
  "-I$S/ipc/libmultiprocess/include"
  "-I$B/src/ipc"
  "-I$B/src"
  "-I$S"
  "-I$S/univalue/include"
  "-I$S/secp256k1/include"
)
TLAC_CORE_LIBS=(
  lib/libbitcoin_ipc.a
  src/ipc/libmultiprocess/libmultiprocess.a
  lib/libbitcoin_consensus.a
  src/univalue/libunivalue.a
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
  lib/libbitcoin_clientversion.a
)
TLAC_SYS_LIBS=(-lcapnp-rpc -lcapnp -lkj-async -lkj -lpthread -ldl)

tlac_fuzz_build
