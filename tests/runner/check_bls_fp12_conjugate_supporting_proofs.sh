#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-conjugate-status.json" "$output/checked-equal-bls-fp12-conjugate.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-conjugate-dependencies.json"
lake build +Proofs.BlsFp12ConjugateEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12ConjugateVectors.lean > "$output/bls-fp12-conjugate-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsFp12Conjugate.lean
python3 tests/runner/generate_bls_fp12_conjugate_sail.py --check
lake env lean tests/runner/lean/CheckBlsFp12Conjugate.lean > "$output/bls-fp12-conjugate-axioms.log"
python3 -I tests/runner/check_bls_fp12_conjugate_linked_images.py > "$output/bls-fp12-conjugate-artifacts.json"
python3 -I tests/runner/check_bls_fp12_conjugate_linked_images.py --accelerated > "$output/bls-fp12-conjugate-artifacts-accelerated.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12ConjugateEqual "$output/bls-fp12-conjugate-axioms.log" > "$output/bls-fp12-conjugate-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-conjugate
