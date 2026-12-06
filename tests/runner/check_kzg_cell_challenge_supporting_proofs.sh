#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-cell-challenge-status.json" "$output/checked-equal-kzg-cell-challenge.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-cell-challenge-dependencies.json"
lake build +Proofs.KzgCellChallenge:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgCellChallengeVectors.lean > "$output/kzg-cell-challenge-vectors.log"
lake env lean tests/runner/lean/CheckKzgCellChallenge.lean > "$output/kzg-cell-challenge-axioms.log"
python3 -I tests/runner/check_kzg_cell_challenge_linked_images.py > "$output/kzg-cell-challenge-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgCellChallenge "$output/kzg-cell-challenge-axioms.log" > "$output/kzg-cell-challenge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-cell-challenge
