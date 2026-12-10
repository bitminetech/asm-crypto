#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_CANONICAL_PIN:?provide external candidate pin}"
: "${BLS_FP_CANONICAL_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP_CANONICAL_EXPECTED:?provide independently selected expected statement}"
expected_hash=3e08d8a5e2ad20de3da47d278e4845ac166a0ad4fba77f5928daceb791a37520
printf "%s  %s\n" "$expected_hash" "$BLS_FP_CANONICAL_EXPECTED" | sha256sum -c
cmp "$BLS_FP_CANONICAL_EXPECTED" tests/runner/lean/CheckBlsFpCanonicalStandard.lean
python3 -I tests/runner/verify_bls_fp_canonical_standard_candidate.py "$PWD" "$BLS_FP_CANONICAL_PIN" "$BLS_FP_CANONICAL_PIN_SHA256"
out=build/verification/bls-fp-canonical-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 -I tests/runner/generate_bls_fp_canonical_standard_sail.py --check > "$out/sail-decode.log"
lake build +Proofs.BlsFpCanonical.ARMStandardEqual:olean +Proofs.BlsFpCanonical.RISCVStandardEqual:olean +Proofs.BlsFpCanonical.X86StandardEqual:olean +Proofs.BlsFpCanonical.X86ADXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpCanonicalStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpCanonical.ARMStandardEqual Crypto.BlsFpCanonical.ARM64.StandardCall.bls_fp_canonical_standard.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpCanonical.RISCVStandardEqual Crypto.BlsFpCanonical.RISCV64.StandardCall.bls_fp_canonical_standard.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpCanonical.X86StandardEqual Crypto.BlsFpCanonical.X86_64.StandardCall.bls_fp_canonical_standard.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpCanonical.X86ADXEqual Crypto.BlsFpCanonical.X86_64.ADX.bls_fp_canonical_standard.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp_canonical_standard_images.py > "$out/linked-images.json"
if [ "${BLS_FP_CANONICAL_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp_canonical_standard_native.py --isa \$isa && python3 tests/runner/test_bls_fp_canonical_callers_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 -I tests/runner/test_bls_fp_canonical_standard_native.py --isa "$isa"
    python3 -I tests/runner/test_bls_fp_canonical_callers_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
