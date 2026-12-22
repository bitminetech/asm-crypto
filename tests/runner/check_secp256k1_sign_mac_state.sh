#!/bin/sh
# Check the signer HMAC memory transitions and stack layout.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
module=Proofs.Secp256k1Sign.MacLayout
lake build "+$module:olean"
ulimit -s 524288
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacState.lean >"$output/mac_state-axioms.log"
lake env leanchecker "$module"
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/mac_state-axioms.log" \
    --lean-thread-stack-kb 400000
