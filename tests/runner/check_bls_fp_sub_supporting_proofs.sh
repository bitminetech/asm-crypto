#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-sub-status.json" "$output/checked-equal-bls-fp-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-sub-dependencies.json"
lake build +Proofs.BlsFpSubEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpSubVectors.lean > "$output/bls-fp-sub-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpSub.lean > "$output/bls-fp-sub-axioms.log"
python3 -I tests/runner/check_bls_fp_sub_linked_images.py > "$output/bls-fp-sub-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpSubEqual "$output/bls-fp-sub-axioms.log" > "$output/bls-fp-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-sub
