#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-square-status.json" "$output/checked-equal-bls-fp12-square.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-square-dependencies.json"
lake build +Proofs.BlsFp12SquareEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12SquareVectors.lean > "$output/bls-fp12-square-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp12Square.lean > "$output/bls-fp12-square-axioms.log"
python3 -I tests/runner/check_bls_fp12_square_linked_images.py > "$output/bls-fp12-square-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12SquareEqual "$output/bls-fp12-square-axioms.log" > "$output/bls-fp12-square-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-square
