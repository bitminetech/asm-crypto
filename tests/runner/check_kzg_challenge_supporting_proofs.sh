#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-challenge-status.json" "$output/checked-equal-kzg-challenge.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-challenge-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-challenge-qualified --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgChallenge:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgChallenge.lean > "$output/kzg-challenge-typed.log"
lake env lean tests/runner/lean/KzgChallengeVectors.lean > "$output/kzg-challenge-vectors.log"
lake env lean tests/runner/lean/CheckKzgChallenge.lean > "$output/kzg-challenge-axioms.log"
python3 -I tests/runner/check_kzg_challenge_linked_images.py --mutations > "$output/kzg-challenge-artifacts.json"
python3 -I tests/runner/kzg_challenge_replay.py "$output/kzg-challenge-axioms.log" > "$output/kzg-challenge-kernel.log"
python3 -I tests/runner/hmac_equal.py report --kzg-challenge
