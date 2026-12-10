#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_SIGN_BIT_PIN:?provide external candidate pin}"
: "${BLS_FP_SIGN_BIT_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP_SIGN_BIT_EXPECTED:?provide independently selected expected statement}"
expected_hash=50f1b7ade004f25bf07815f7d76220873289b488c665298e8053b40ad86a5fd6
printf "%s  %s\n" "$expected_hash" "$BLS_FP_SIGN_BIT_EXPECTED" | sha256sum -c
cmp "$BLS_FP_SIGN_BIT_EXPECTED" tests/runner/lean/CheckBlsFpSignBitStandard.lean
python3 -I tests/runner/verify_bls_fp_sign_bit_standard_candidate.py "$PWD" "$BLS_FP_SIGN_BIT_PIN" "$BLS_FP_SIGN_BIT_PIN_SHA256"
out=build/verification/bls-fp-sign-bit-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 tests/runner/generate_bls_fp_sign_bit_standard_sail.py --check > "$out/sail-decode.log"
lake build +Proofs.BlsFpSignBit.ARMStandardEqual:olean +Proofs.BlsFpSignBit.RISCVStandardEqual:olean +Proofs.BlsFpSignBit.X86StandardEqual:olean +Proofs.BlsFpSignBit.X86ADXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpSignBitStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpSignBit.ARMStandardEqual Crypto.BlsFpSignBit.ARM64.StandardCall.bls_fp_sign_bit_standard.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpSignBit.RISCVStandardEqual Crypto.BlsFpSignBit.RISCV64.StandardCall.bls_fp_sign_bit_standard.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpSignBit.X86StandardEqual Crypto.BlsFpSignBit.X86_64.StandardCall.bls_fp_sign_bit_standard.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpSignBit.X86ADXEqual Crypto.BlsFpSignBit.X86_64.ADX.bls_fp_sign_bit_adx.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp_sign_bit_standard_images.py > "$out/linked-images.json"
if [ "${BLS_FP_SIGN_BIT_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp_canonical_callers_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 tests/runner/test_bls_fp_canonical_callers_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
