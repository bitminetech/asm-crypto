#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-neg-status.json" "$output/checked-equal-bls-g1-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-neg-dependencies.json"
lake build +Proofs.BlsG1NegCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedBlsG1NegCanonical.lean > "$output/bls-g1-neg-statement.log"
lake env lean tests/runner/lean/BlsG1NegVectors.lean > "$output/bls-g1-neg-vectors.log"
lake env lean tests/runner/lean/CheckBlsG1Neg.lean > "$output/bls-g1-neg-axioms.log"
lake env lean tests/runner/lean/CheckBlsG1NegBridge.lean > "$output/bls-g1-neg-bridge-axioms.log"
python3 -I tests/runner/check_bls_g1_neg_linked_images.py > "$output/bls-g1-neg-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1NegCanonicalEqual "$output/bls-g1-neg-axioms.log" "$output/bls-g1-neg-bridge-axioms.log" --lean-thread-stack-kb 800000 > "$output/bls-g1-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-neg
