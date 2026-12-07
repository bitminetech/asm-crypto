#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g2-affine-status.json" "$output/checked-equal-bls-g2-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-affine-dependencies.json"
lake build +Proofs.BlsG2AffineEqual:olean +Proofs.BlsG2Affine.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG2AffineVectors.lean > "$output/bls-g2-affine-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG2Affine.lean > "$output/bls-g2-affine-axioms.log"
python3 -I tests/runner/check_bls_g2_affine_linked_images.py > "$output/bls-g2-affine-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2AffineEqual "$output/bls-g2-affine-axioms.log" > "$output/bls-g2-affine-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g2-affine
