#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-cell-challenge-status.json" "$output/checked-equal-kzg-cell-challenge.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-cell-challenge-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-cell-challenge --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgCellChallenge:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgCellChallenge.lean > "$output/kzg-cell-challenge-typed.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/KzgCellChallengeVectors.lean > "$output/kzg-cell-challenge-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckKzgCellChallenge.lean > "$output/kzg-cell-challenge-axioms.log"
python3 -I tests/runner/check_kzg_cell_challenge_linked_images.py --mutations > "$output/kzg-cell-challenge-artifacts.json"
python3 -I tests/runner/kzg_challenge_replay.py "$output/kzg-cell-challenge-axioms.log" KzgCellChallenge > "$output/kzg-cell-challenge-kernel.log"
python3 -I tests/runner/hmac_equal.py report --kzg-cell-challenge
