#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-sub-status.json" "$output/checked-equal-bls-fp6-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-sub-dependencies.json"
lake build +Proofs.BlsFp6SubEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp6SubVectors.lean > "$output/bls-fp6-sub-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp6Sub.lean > "$output/bls-fp6-sub-axioms.log"
python3 -I tests/runner/check_bls_fp6_sub_linked_images.py > "$output/bls-fp6-sub-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6SubEqual "$output/bls-fp6-sub-axioms.log" > "$output/bls-fp6-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-sub
