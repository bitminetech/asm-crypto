#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-challenge-status.json" "$output/checked-equal-kzg-challenge.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-challenge-dependencies.json"
lake build +Proofs.KzgChallenge:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgChallengeVectors.lean > "$output/kzg-challenge-vectors.log"
lake env lean tests/runner/lean/CheckKzgChallenge.lean > "$output/kzg-challenge-axioms.log"
python3 -I tests/runner/check_kzg_challenge_linked_images.py > "$output/kzg-challenge-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgChallenge "$output/kzg-challenge-axioms.log" > "$output/kzg-challenge-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-challenge
