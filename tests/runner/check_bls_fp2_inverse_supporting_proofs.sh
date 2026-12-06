#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-inverse-status.json" "$output/checked-equal-bls-fp2-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-inverse-dependencies.json"
lake build +Proofs.BlsFp2InverseEqual:olean +Proofs.BlsFp2Inverse.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2InverseVectors.lean > "$output/bls-fp2-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Inverse.lean > "$output/bls-fp2-inverse-axioms.log"
python3 -I tests/runner/check_bls_fp2_inverse_linked_images.py > "$output/bls-fp2-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2InverseEqual "$output/bls-fp2-inverse-axioms.log" > "$output/bls-fp2-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-inverse
