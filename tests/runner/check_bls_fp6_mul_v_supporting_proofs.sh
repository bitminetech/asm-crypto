#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-mul-v-status.json" "$output/checked-equal-bls-fp6-mul-v.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-mul-v-dependencies.json"
lake build +Proofs.BlsFp6MulVEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp6MulVVectors.lean > "$output/bls-fp6-mul-v-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp6MulV.lean > "$output/bls-fp6-mul-v-axioms.log"
python3 -I tests/runner/check_bls_fp6_mul_v_linked_images.py > "$output/bls-fp6-mul-v-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6MulVEqual "$output/bls-fp6-mul-v-axioms.log" > "$output/bls-fp6-mul-v-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-mul-v
