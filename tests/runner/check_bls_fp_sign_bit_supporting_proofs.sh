#!/bin/sh
# Run with pinned Lean and LLVM and all seven baseline and six accelerated images.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-sign-bit-status.json" "$output/checked-equal-bls-fp-sign-bit.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-sign-bit-dependencies.json"
python3 tests/runner/generate_bls_fp_sign_bit_standard_sail.py --check
lake build +Proofs.BlsFpSignBitStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpSignBitStandard.lean > "$output/bls-fp-sign-bit-axioms.log"
python3 -I tests/runner/check_bls_fp_sign_bit_standard_images.py > "$output/bls-fp-sign-bit-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpSignBitStandardEqual "$output/bls-fp-sign-bit-axioms.log" --isa-module ARM64 Proofs.BlsFpSignBit.ARMStandardEqual --isa-module RISCV64 Proofs.BlsFpSignBit.RISCVStandardEqual --isa-module X86_64 Proofs.BlsFpSignBitStandardEqual > "$output/bls-fp-sign-bit-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-sign-bit
