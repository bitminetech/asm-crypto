#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sign-bit-status.json" "$output/checked-equal-bls-fp2-sign-bit.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sign-bit-dependencies.json"
lake build +Proofs.BlsFp2SignBitEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2SignBitVectors.lean > "$output/bls-fp2-sign-bit-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp2SignBit.lean > "$output/bls-fp2-sign-bit-axioms.log"
python3 -I tests/runner/check_bls_fp2_sign_bit_linked_images.py > "$output/bls-fp2-sign-bit-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SignBitEqual "$output/bls-fp2-sign-bit-axioms.log" > "$output/bls-fp2-sign-bit-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sign-bit
