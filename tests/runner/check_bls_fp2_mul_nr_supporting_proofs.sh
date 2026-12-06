#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-nr-status.json" "$output/checked-equal-bls-fp2-mul-nr.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-nr-dependencies.json"
lake build +Proofs.BlsFp2MulNrEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2MulNrVectors.lean > "$output/bls-fp2-mul-nr-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2MulNr.lean > "$output/bls-fp2-mul-nr-axioms.log"
python3 -I tests/runner/check_bls_fp2_mul_nr_linked_images.py > "$output/bls-fp2-mul-nr-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulNrEqual "$output/bls-fp2-mul-nr-axioms.log" > "$output/bls-fp2-mul-nr-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul-nr
