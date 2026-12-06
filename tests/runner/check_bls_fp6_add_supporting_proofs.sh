#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-add-status.json" "$output/checked-equal-bls-fp6-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-add-dependencies.json"
lake build +Proofs.BlsFp6AddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp6AddVectors.lean > "$output/bls-fp6-add-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp6Add.lean > "$output/bls-fp6-add-axioms.log"
python3 -I tests/runner/check_bls_fp6_add_linked_images.py > "$output/bls-fp6-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6AddEqual "$output/bls-fp6-add-axioms.log" > "$output/bls-fp6-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-add
