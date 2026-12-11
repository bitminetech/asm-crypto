#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-neg-status.json" "$output/checked-equal-bls-fp6-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-neg-dependencies.json"
lake build +Proofs.BlsFp6NegStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp6NegVectors.lean > "$output/bls-fp6-neg-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsFp6NegStandard.lean
python3 tests/runner/generate_bls_fp6_neg_standard_sail.py --check
lake env lean tests/runner/lean/CheckBlsFp6Neg.lean > "$output/bls-fp6-neg-axioms.log"
python3 -I tests/runner/check_bls_fp6_neg_standard_linked_images.py > "$output/bls-fp6-neg-artifacts.json"
python3 -I tests/runner/check_bls_fp6_neg_standard_linked_images.py --accelerated > "$output/bls-fp6-neg-artifacts-accelerated.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6NegStandardEqual "$output/bls-fp6-neg-axioms.log" > "$output/bls-fp6-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-neg
