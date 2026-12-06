#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-add-status.json" "$output/checked-equal-bls-fp-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-add-dependencies.json"
lake build +Proofs.BlsFpAddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpAddVectors.lean > "$output/bls-fp-add-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpAdd.lean > "$output/bls-fp-add-axioms.log"
python3 -I tests/runner/check_bls_fp_add_linked_images.py > "$output/bls-fp-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpAddEqual "$output/bls-fp-add-axioms.log" > "$output/bls-fp-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-add
