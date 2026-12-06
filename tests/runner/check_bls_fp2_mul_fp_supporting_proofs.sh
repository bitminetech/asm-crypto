#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-fp-status.json" "$output/checked-equal-bls-fp2-mul-fp.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-fp-dependencies.json"
lake build +Proofs.BlsFp2MulFpEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2MulFpVectors.lean > "$output/bls-fp2-mul-fp-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2MulFp.lean > "$output/bls-fp2-mul-fp-axioms.log"
python3 -I tests/runner/check_bls_fp2_mul_fp_linked_images.py > "$output/bls-fp2-mul-fp-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulFpEqual "$output/bls-fp2-mul-fp-axioms.log" > "$output/bls-fp2-mul-fp-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul-fp
