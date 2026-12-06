#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-cyclotomic-square-status.json" "$output/checked-equal-bls-fp12-cyclotomic-square.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-cyclotomic-square-dependencies.json"
lake build +Proofs.BlsFp12CyclotomicSquareEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12CyclotomicSquareVectors.lean > "$output/bls-fp12-cyclotomic-square-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp12CyclotomicSquare.lean > "$output/bls-fp12-cyclotomic-square-axioms.log"
python3 -I tests/runner/check_bls_fp12_cyclotomic_square_linked_images.py > "$output/bls-fp12-cyclotomic-square-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12CyclotomicSquareEqual "$output/bls-fp12-cyclotomic-square-axioms.log" > "$output/bls-fp12-cyclotomic-square-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-cyclotomic-square
