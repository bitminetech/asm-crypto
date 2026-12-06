#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-sign-bit-status.json" "$output/checked-equal-bls-fp-sign-bit.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-sign-bit-dependencies.json"
lake build +Proofs.BlsFpSignBitEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpSignBitVectors.lean > "$output/bls-fp-sign-bit-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpSignBit.lean > "$output/bls-fp-sign-bit-axioms.log"
python3 -I tests/runner/check_bls_fp_sign_bit_linked_images.py > "$output/bls-fp-sign-bit-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpSignBitEqual "$output/bls-fp-sign-bit-axioms.log" > "$output/bls-fp-sign-bit-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-sign-bit
