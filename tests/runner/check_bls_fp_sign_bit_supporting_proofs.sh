#!/bin/sh
# Receipt generation requires an independently selected external semantic pin.
set -eu
cd "$(dirname "$0")/../.."
sh tests/runner/check_bls_fp_sign_bit_standard_candidate.sh
cp build/verification/bls-fp-sign-bit-standard/statement-axioms.log build/verification/bls-fp-sign-bit-axioms.log
cat build/verification/bls-fp-sign-bit-standard/kernel-arm.log build/verification/bls-fp-sign-bit-standard/kernel-riscv.log build/verification/bls-fp-sign-bit-standard/kernel-x86.log build/verification/bls-fp-sign-bit-standard/kernel-adx.log > build/verification/bls-fp-sign-bit-kernel.log
python3 -I tests/runner/hmac_equal.py report --bls-fp-sign-bit
