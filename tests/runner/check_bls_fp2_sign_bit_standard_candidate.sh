#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP2_SIGN_BIT_PIN:?provide external candidate pin}"
: "${BLS_FP2_SIGN_BIT_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP2_SIGN_BIT_EXPECTED:?provide independently selected expected statement}"
expected_hash=0cd7cf78938ad5364359bf91ec815eee1a25cac799ebf7107e34657dcd2b5b58
printf "%s  %s\n" "$expected_hash" "$BLS_FP2_SIGN_BIT_EXPECTED" | sha256sum -c
cmp "$BLS_FP2_SIGN_BIT_EXPECTED" tests/runner/lean/CheckBlsFp2SignBitStandard.lean
python3 -I tests/runner/verify_bls_fp2_sign_bit_standard_candidate.py "$PWD" "$BLS_FP2_SIGN_BIT_PIN" "$BLS_FP2_SIGN_BIT_PIN_SHA256"
out=build/verification/bls-fp2-sign-bit-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 tests/runner/generate_bls_fp2_sign_bit_standard_sail.py --check > "$out/sail-decode.log"
lake build +Proofs.BlsFp2SignBit.ARMStandardEqual:olean +Proofs.BlsFp2SignBit.RISCVStandardEqual:olean +Proofs.BlsFp2SignBit.X86StandardEqual:olean +Proofs.BlsFp2SignBit.X86ADXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFp2SignBitStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2SignBit.ARMStandardEqual Crypto.BlsFp2SignBit.ARM64.StandardCall.bls_fp2_sign_bit.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2SignBit.RISCVStandardEqual Crypto.BlsFp2SignBit.RISCV64.StandardCall.bls_fp2_sign_bit.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2SignBit.X86StandardEqual Crypto.BlsFp2SignBit.X86_64.StandardCall.bls_fp2_sign_bit.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2SignBit.X86ADXEqual Crypto.BlsFp2SignBit.X86_64.ADX.bls_fp2_sign_bit.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp2_sign_bit_standard_images.py > "$out/linked-images.json"
if [ "${BLS_FP2_SIGN_BIT_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp2_sign_bit_standard_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 tests/runner/test_bls_fp2_sign_bit_standard_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
