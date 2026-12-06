#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-neg-status.json" "$output/checked-equal-bls-fp2-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-neg-dependencies.json"
lake build +Proofs.BlsFp2NegEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2NegVectors.lean > "$output/bls-fp2-neg-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2Neg.lean > "$output/bls-fp2-neg-axioms.log"
python3 -I tests/runner/check_bls_fp2_neg_linked_images.py > "$output/bls-fp2-neg-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2NegEqual "$output/bls-fp2-neg-axioms.log" > "$output/bls-fp2-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-neg
