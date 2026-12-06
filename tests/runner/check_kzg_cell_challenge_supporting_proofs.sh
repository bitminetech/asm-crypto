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
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgCellChallenge "$output/kzg-cell-challenge-axioms.log" \
  --isa-module ARM64 Proofs.KzgCellChallenge.ARMEqual \
  --isa-module X86_64 Proofs.KzgCellChallenge.X86Equal \
  --isa-module RISCV64 Proofs.KzgCellChallenge.RISCVEqual > "$output/kzg-cell-challenge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-cell-challenge
