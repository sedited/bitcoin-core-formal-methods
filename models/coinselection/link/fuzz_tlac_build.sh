#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")" && pwd)
source "$L/../../../tools/fuzz_tlac_common.sh"

TLAC_NAME=coinselection
TLAC_DEFAULT_CFG=high_feerate_core
tlac_fuzz_init

tlac_run_cfgs "$CFG"

TLAC_EXTRA_SRCS=(wallet/coinselection.cpp)
TLAC_CORE_LIBS=(
  lib/libbitcoin_common.a
  lib/libbitcoin_consensus.a
  lib/libbitcoin_util.a
  lib/libbitcoin_crypto.a
  src/secp256k1/lib/libsecp256k1.a
  lib/libbitcoin_clientversion.a
)

tlac_fuzz_build
