#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-inverse-status.json" "$output/checked-equal-bls-fp6-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-inverse-dependencies.json"
lake build +Proofs.BlsFp6InverseEqual:olean +Proofs.BlsFp6Inverse.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp6InverseVectors.lean > "$output/bls-fp6-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6Inverse.lean > "$output/bls-fp6-inverse-axioms.log"
python3 -I tests/runner/check_bls_fp6_inverse_linked_images.py > "$output/bls-fp6-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6InverseEqual "$output/bls-fp6-inverse-axioms.log" > "$output/bls-fp6-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-inverse
