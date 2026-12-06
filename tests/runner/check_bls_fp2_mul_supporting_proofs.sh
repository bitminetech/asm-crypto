#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-status.json" "$output/checked-equal-bls-fp2-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-dependencies.json"
lake build +Proofs.BlsFp2MulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2MulVectors.lean > "$output/bls-fp2-mul-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2Mul.lean > "$output/bls-fp2-mul-axioms.log"
python3 -I tests/runner/check_bls_fp2_mul_linked_images.py > "$output/bls-fp2-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulEqual "$output/bls-fp2-mul-axioms.log" > "$output/bls-fp2-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul
