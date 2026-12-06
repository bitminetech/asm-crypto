#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-mul-line-status.json" "$output/checked-equal-bls-fp12-mul-line.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-mul-line-dependencies.json"
lake build +Proofs.BlsFp12MulLineEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12MulLineVectors.lean > "$output/bls-fp12-mul-line-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp12MulLine.lean > "$output/bls-fp12-mul-line-axioms.log"
python3 -I tests/runner/check_bls_fp12_mul_line_linked_images.py > "$output/bls-fp12-mul-line-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12MulLineEqual "$output/bls-fp12-mul-line-axioms.log" > "$output/bls-fp12-mul-line-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-mul-line
