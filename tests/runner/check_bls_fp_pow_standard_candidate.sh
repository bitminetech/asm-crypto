#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_POW_PIN:?provide external candidate pin}"
: "${BLS_FP_POW_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP_POW_EXPECTED:?provide independently selected expected statement}"
expected_hash=b49c6b6974af10decd4673bc22145f084b3144cdb5f5d2d5b3f68e8e244a50d6
printf "%s  %s\n" "$expected_hash" "$BLS_FP_POW_EXPECTED" | sha256sum -c
cmp "$BLS_FP_POW_EXPECTED" tests/runner/lean/CheckBlsFpPowStandard.lean
python3 -I tests/runner/verify_bls_fp_pow_standard_candidate.py "$PWD" "$BLS_FP_POW_PIN" "$BLS_FP_POW_PIN_SHA256"
out=build/verification/bls-fp-pow-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated --image bls-fp-pow-standard --check > "$out/sail-decode.log"
lake build +Proofs.BlsFpPow.ARMStandardScheduledValue:olean +Proofs.BlsFpPow.RISCVStandardEqual:olean +Proofs.BlsFpPow.X86StandardEqual:olean +Proofs.BlsFpPow.X86ADXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpPowStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.ARMStandardScheduledValue Crypto.BlsFpPow.ARM64.Standard.bls_fp_pow.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.RISCVStandardEqual Crypto.BlsFpPow.RISCV64.Standard.bls_fp_pow.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.X86StandardEqual Crypto.BlsFpPow.X86_64.Standard.StandardCall.bls_fp_pow.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.X86ADXEqual Crypto.BlsFpPow.X86_64.Standard.ADX.bls_fp_pow.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp_pow_standard_linked_images.py > "$out/linked-images.json"
if [ "${BLS_FP_POW_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp_pow_standard_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 tests/runner/test_bls_fp_pow_standard_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
