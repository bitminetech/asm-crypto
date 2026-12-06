#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-add-affine-status.json" "$output/checked-equal-bls-g1-add-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-add-affine-dependencies.json"
lake build +Proofs.BlsG1AddAffineEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsG1AddAffineVectors.lean > "$output/bls-g1-add-affine-vectors.log"
lake env lean tests/runner/lean/CheckBlsG1AddAffine.lean > "$output/bls-g1-add-affine-axioms.log"
python3 -I tests/runner/check_bls_g1_add_affine_linked_images.py > "$output/bls-g1-add-affine-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1AddAffineEqual "$output/bls-g1-add-affine-axioms.log" > "$output/bls-g1-add-affine-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-add-affine
