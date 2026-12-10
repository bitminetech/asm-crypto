#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_POW_PIN:?provide external candidate pin}"
: "${BLS_FP_POW_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP_POW_EXPECTED:?provide independently selected expected statement}"
: "${BLS_FP_POW_EXPECTED_SHA256:?provide independently selected expected statement digest}"
printf "%s  %s\n" "$BLS_FP_POW_EXPECTED_SHA256" "$BLS_FP_POW_EXPECTED" | sha256sum -c
cmp "$BLS_FP_POW_EXPECTED" tests/runner/lean/ExpectedBlsFpPowAmbient.lean
python3 -I tests/runner/verify_bls_fp_pow_standard_candidate.py "$PWD" "$BLS_FP_POW_PIN" "$BLS_FP_POW_PIN_SHA256"
out=build/verification/bls-fp-pow-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated --image bls-fp-pow-standard --check > "$out/sail-decode.log"
lake build +Proofs.BlsFpPowStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 "$BLS_FP_POW_EXPECTED" > "$out/expected.log"
lake env lean tests/runner/lean/CheckBlsFpPowStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.ARMStandardAmbient Crypto.BlsFpPow.ARM64.Standard.Ambient.bls_fp_pow.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.RISCVStandardAmbient Crypto.BlsFpPow.RISCV64.Standard.Ambient.bls_fp_pow.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.X86StandardAmbient Crypto.BlsFpPow.X86_64.Standard.Ambient.Baseline.bls_fp_pow.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpPow.X86StandardAmbient Crypto.BlsFpPow.X86_64.Standard.Ambient.Accelerated.bls_fp_pow.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp_pow_standard_linked_images.py > "$out/linked-images.json"
if [ "${BLS_FP_POW_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp_pow_standard_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 tests/runner/test_bls_fp_pow_standard_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
