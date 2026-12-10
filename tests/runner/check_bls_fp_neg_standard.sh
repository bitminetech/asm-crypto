#!/bin/sh
# Canonical private standard-ABI gate. Run after all platform builds with the pinned Lean and LLVM tools.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_NEG_STANDARD_PIN:?provide the independently selected external candidate pin}"
: "${BLS_FP_NEG_STANDARD_PIN_SHA256:?provide the independently selected pin digest}"
python3 -I tests/runner/verify_bls_fp_neg_standard_candidate.py "$PWD" "$BLS_FP_NEG_STANDARD_PIN" "$BLS_FP_NEG_STANDARD_PIN_SHA256"
output=build/verification/bls-fp-neg-standard
mkdir -p "$output"
python3 -I tests/runner/check_lean_dependencies.py > "$output/dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp-neg-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFpNeg.ARM64StandardEqual:olean +Proofs.BlsFpNeg.X86StandardEqual:olean +Proofs.BlsFpNeg.RISCV64StandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpNegStandard.lean > "$output/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpNeg.ARM64StandardEqual Crypto.BlsFpNeg.ARM64.Standard.Actual.bls_fp_neg.equal > "$output/kernel-ARM.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpNeg.X86StandardEqual Crypto.BlsFpNeg.X86_64.Standard.ActualRules.bls_fp_neg.equal > "$output/kernel-X86.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFpNeg.RISCV64StandardEqual Crypto.BlsFpNeg.RISCV64.Standard.Actual.bls_fp_neg.equal > "$output/kernel-RISCV.log" 2>&1
python3 -I tests/runner/check_bls_fp_neg_standard_linked_images.py > "$output/baseline.json"
python3 -I tests/runner/check_bls_fp_neg_standard_linked_images.py --accelerated > "$output/accelerated.json"
python3 -I tests/runner/check_bls_fp_neg_linked_images.py --accelerated > "$output/canonical-accelerated.json"
if [ "${BLS_FP_NEG_STANDARD_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" -w /src asm-crypto-fv-pinned python3 tests/runner/check_bls_fp_neg_standard_vectors.py > "$output/native-vectors.log"
else
  python3 -I tests/runner/check_bls_fp_neg_standard_vectors.py > "$output/native-vectors.log"
fi
