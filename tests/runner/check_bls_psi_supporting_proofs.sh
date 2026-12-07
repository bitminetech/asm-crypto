#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-psi-status.json" "$output/checked-equal-bls-psi.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-psi-dependencies.json"
lake build +Proofs.BlsPsiEqual:olean +Proofs.BlsPsi.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsPsiVectors.lean > "$output/bls-psi-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsPsi.lean > "$output/bls-psi-axioms.log"
python3 -I tests/runner/check_bls_psi_linked_images.py > "$output/bls-psi-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsPsiEqual "$output/bls-psi-axioms.log" > "$output/bls-psi-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-psi
