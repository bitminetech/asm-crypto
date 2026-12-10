#!/bin/sh
# Exact producer, externally selected semantic pin, and native image gate.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_TO_BYTES_PIN:?provide external candidate pin}"
: "${BLS_FP_TO_BYTES_PIN_SHA256:?provide independently selected pin digest}"
: "${BLS_FP_TO_BYTES_EXPECTED:?provide independently selected expected statement}"
expected_hash=6e7c9dccefe8a1745a3a56843f2345eefd37b887b630188696f217d653fb4aad
printf "%s  %s\n" "$expected_hash" "$BLS_FP_TO_BYTES_EXPECTED" | sha256sum -c
cmp "$BLS_FP_TO_BYTES_EXPECTED" tests/runner/lean/CheckBlsFpToBytesStandard.lean
python3 -I tests/runner/verify_bls_fp_to_bytes_standard_candidate.py "$PWD" "$BLS_FP_TO_BYTES_PIN" "$BLS_FP_TO_BYTES_PIN_SHA256"
out=build/verification/bls-fp-to-bytes-standard
mkdir -p "$out"
python3 -I tests/runner/check_lean_dependencies.py > "$out/dependencies.json"
python3 tests/runner/generate_bls_fp_to_bytes_standard_sail.py --check > "$out/sail-decode.log"
lake build +Proofs.BlsFpToBytes.ARMStandardEqual:olean +Proofs.BlsFpToBytes.RISCVStandardEqual:olean +Proofs.BlsFpToBytes.X86StandardEqual:olean +Proofs.BlsFpToBytes.X86ADXEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpToBytesStandard.lean > "$out/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpToBytes.ARMStandardEqual Crypto.BlsFpToBytes.ARM64.StandardCall.bls_fp_to_bytes.equal > "$out/kernel-arm.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpToBytes.RISCVStandardEqual Crypto.BlsFpToBytes.RISCV64.StandardCall.bls_fp_to_bytes.equal > "$out/kernel-riscv.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpToBytes.X86StandardEqual Crypto.BlsFpToBytes.X86_64.StandardCall.bls_fp_to_bytes.equal > "$out/kernel-x86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpToBytes.X86ADXEqual Crypto.BlsFpToBytes.X86_64.ADX.bls_fp_to_bytes.equal > "$out/kernel-adx.log" 2>&1
python3 -I tests/runner/check_bls_fp_to_bytes_standard_images.py > "$out/linked-images.json"
if [ "${BLS_FP_TO_BYTES_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned sh -c "for isa in x86_64 arm64 riscv64; do python3 tests/runner/test_bls_fp_canonical_callers_native.py --isa \$isa || exit 1; done" > "$out/native-vectors.log"
else
  for isa in x86_64 arm64 riscv64; do
    python3 tests/runner/test_bls_fp_canonical_callers_native.py --isa "$isa"
  done > "$out/native-vectors.log"
fi
