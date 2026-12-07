#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-psi2-status.json" "$output/checked-equal-bls-psi2.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-psi2-dependencies.json"
lake build +Proofs.BlsPsi2Equal:olean +Proofs.BlsPsi2.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsPsi2Vectors.lean > "$output/bls-psi2-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsPsi2.lean > "$output/bls-psi2-axioms.log"
python3 -I tests/runner/check_bls_psi2_linked_images.py > "$output/bls-psi2-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsPsi2Equal "$output/bls-psi2-axioms.log" > "$output/bls-psi2-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-psi2
