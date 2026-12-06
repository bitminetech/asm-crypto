#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-mul-status.json" "$output/checked-equal-bls-fp-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-mul-dependencies.json"
lake build +Proofs.BlsFpMulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpMulVectors.lean > "$output/bls-fp-mul-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpMul.lean > "$output/bls-fp-mul-axioms.log"
python3 -I tests/runner/check_bls_fp_mul_linked_images.py > "$output/bls-fp-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpMulEqual "$output/bls-fp-mul-axioms.log" > "$output/bls-fp-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-mul
