#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-add-status.json" "$output/checked-equal-bls-fp2-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-add-dependencies.json"
lake build +Proofs.BlsFp2AddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2AddVectors.lean > "$output/bls-fp2-add-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2Add.lean > "$output/bls-fp2-add-axioms.log"
python3 -I tests/runner/check_bls_fp2_add_linked_images.py > "$output/bls-fp2-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2AddEqual "$output/bls-fp2-add-axioms.log" > "$output/bls-fp2-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-add
