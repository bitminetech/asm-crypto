#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-inverse-status.json" "$output/checked-equal-bls-fp-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-inverse-dependencies.json"
lake build +Proofs.BlsFpInverseEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpInverseVectors.lean > "$output/bls-fp-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpInverse.lean > "$output/bls-fp-inverse-axioms.log"
python3 -I tests/runner/check_bls_fp_inverse_linked_images.py > "$output/bls-fp-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpInverseEqual "$output/bls-fp-inverse-axioms.log" > "$output/bls-fp-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-inverse
