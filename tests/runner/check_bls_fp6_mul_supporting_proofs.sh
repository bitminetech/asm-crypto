#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-mul-status.json" "$output/checked-equal-bls-fp6-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-mul-dependencies.json"
lake build +Proofs.BlsFp6MulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp6MulVectors.lean > "$output/bls-fp6-mul-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp6Mul.lean > "$output/bls-fp6-mul-axioms.log"
python3 -I tests/runner/check_bls_fp6_mul_linked_images.py > "$output/bls-fp6-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6MulEqual "$output/bls-fp6-mul-axioms.log" > "$output/bls-fp6-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-mul
