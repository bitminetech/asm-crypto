#!/bin/sh
# Verification at the level of the arithmetic and point-operation references.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
module=Proofs.Secp256k1Verify.Check
lake build "+$module:olean"
ulimit -s 1048576
lake env lean --tstack=800000 tests/runner/lean/CheckSecp256k1VerifyCalls.lean >"$output/verify-axioms.log"
lake env leanchecker "$module"
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/verify-axioms.log" \
    --lean-thread-stack-kb 800000
