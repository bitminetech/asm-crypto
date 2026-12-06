#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-square-status.json" "$output/checked-equal-bls-fp2-square.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-square-dependencies.json"
lake build +Proofs.BlsFp2SquareEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2SquareVectors.lean > "$output/bls-fp2-square-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2Square.lean > "$output/bls-fp2-square-axioms.log"
python3 -I tests/runner/check_bls_fp2_square_linked_images.py > "$output/bls-fp2-square-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SquareEqual "$output/bls-fp2-square-axioms.log" > "$output/bls-fp2-square-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-square
