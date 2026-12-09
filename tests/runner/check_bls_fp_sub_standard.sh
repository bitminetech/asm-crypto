#!/bin/sh
# Candidate-only standard-ABI gate. Run after all platform builds with the pinned Lean and LLVM tools.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_SUB_STANDARD_PIN:?provide the independently selected external candidate pin}"
: "${BLS_FP_SUB_STANDARD_PIN_SHA256:?provide the independently selected pin digest}"
python3 -I tests/runner/verify_bls_fp_sub_standard_candidate.py "$PWD" "$BLS_FP_SUB_STANDARD_PIN" "$BLS_FP_SUB_STANDARD_PIN_SHA256"
output=build/verification/bls-fp-sub-standard
mkdir -p "$output"
python3 -I tests/runner/check_lean_dependencies.py > "$output/dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp-sub-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFpSub.ARMStandardEqual:olean +Proofs.BlsFpSub.X86StandardEqual:olean +Proofs.BlsFpSub.RISCVStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpSubStandard.lean > "$output/statement-axioms.log"
for item in ARM:ARM64 X86:X86_64 RISCV:RISCV64; do
  isa=${item%%:*}
  arch=${item#*:}
  lake env lean --run tests/runner/lean/ReplayEqual.lean "Proofs.BlsFpSub.${isa}StandardEqual" "Crypto.BlsFpSub.${arch}.Standard.bls_fp_sub_standard.equal" > "$output/kernel-${isa}.log" 2>&1
done
python3 -I tests/runner/check_bls_fp_sub_standard_linked_images.py > "$output/baseline.json"
python3 -I tests/runner/check_bls_fp_sub_standard_linked_images.py --accelerated > "$output/accelerated.json"
python3 -I tests/runner/check_bls_fp_sub_linked_images.py > "$output/legacy.json"
if [ "${BLS_FP_SUB_STANDARD_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" asm-crypto-fv-pinned python3 tests/runner/check_bls_fp_sub_standard_vectors.py > "$output/native-vectors.log"
else
  python3 -I tests/runner/check_bls_fp_sub_standard_vectors.py > "$output/native-vectors.log"
fi
