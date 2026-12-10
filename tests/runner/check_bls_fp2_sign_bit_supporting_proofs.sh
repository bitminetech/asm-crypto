#!/bin/sh
# Run with pinned Lean and LLVM and all seven baseline and six accelerated images.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sign-bit-status.json" "$output/checked-equal-bls-fp2-sign-bit.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sign-bit-dependencies.json"
python3 tests/runner/generate_bls_fp2_sign_bit_standard_sail.py --check
lake build +Proofs.BlsFp2SignBitStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedBlsFp2SignBitAmbient.lean > "$output/bls-fp2-sign-bit-axioms.log"
python3 -I tests/runner/check_bls_fp2_sign_bit_standard_images.py > "$output/bls-fp2-sign-bit-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SignBitStandardEqual "$output/bls-fp2-sign-bit-axioms.log" --isa-module ARM64 Proofs.BlsFp2SignBit.ARMStandardEqual --isa-module RISCV64 Proofs.BlsFp2SignBit.RISCVStandardEqual --isa-module X86_64 Proofs.BlsFp2SignBitStandardEqual > "$output/bls-fp2-sign-bit-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sign-bit
