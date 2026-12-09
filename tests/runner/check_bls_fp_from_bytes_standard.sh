#!/bin/sh
# Candidate gate: pin and digest are selected outside this checkout.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_FP_FROM_BYTES_STANDARD_PIN:?provide the independently selected external candidate pin}"
: "${BLS_FP_FROM_BYTES_STANDARD_PIN_SHA256:?provide its independently selected digest}"
python3 -I tests/runner/verify_bls_fp_from_bytes_standard_candidate.py "$PWD" "$BLS_FP_FROM_BYTES_STANDARD_PIN" "$BLS_FP_FROM_BYTES_STANDARD_PIN_SHA256"
output=build/verification/bls-fp-from-bytes-standard
mkdir -p "$output"
python3 -I tests/runner/check_lean_dependencies.py > "$output/dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp-from-bytes-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFpFromBytes.ARMStandardEqual:olean +Proofs.BlsFpFromBytes.X86StandardEqual:olean +Proofs.BlsFpFromBytes.X86ADXStandardEqual:olean +Proofs.BlsFpFromBytes.RISCVStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/CheckBlsFpFromBytesStandard.lean > "$output/statement-axioms.log"
lake env lean tests/runner/lean/DescribeBlsFpFromBytesStandard.lean > "$output/definitions.log"
for item in ARMStandard:StandardARM64 X86Standard:StandardX86_64 X86ADXStandard:StandardADXX86_64 RISCVStandard:StandardRISCV64; do
  module=${item%%:*}
  arch=${item#*:}
  lake env lean --tstack=800000 --run tests/runner/lean/ReplayEqual.lean "Proofs.BlsFpFromBytes.${module}Equal" "Crypto.BlsFpFromBytes.${arch}.bls_fp_from_bytes_standard.equal" > "$output/kernel-${module}.log" 2>&1
done
python3 -I tests/runner/check_bls_fp_from_bytes_standard_images.py > "$output/baseline.json"
python3 -I tests/runner/check_bls_fp_from_bytes_standard_images.py --accelerated > "$output/accelerated.json"
python3 -I tests/runner/check_bls_fp_from_bytes_linked_images.py > "$output/legacy.json"
for isa in x86_64 arm64 riscv64; do
  if [ "${BLS_FP_FROM_BYTES_STANDARD_DOCKER:-0}" = 1 ]; then
    sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" asm-crypto-fv-pinned python3 tests/runner/test_bls_fp_from_bytes_standard_native.py --isa "$isa" > "$output/vectors-${isa}.log"
  else
    python3 -I tests/runner/test_bls_fp_from_bytes_standard_native.py --isa "$isa" > "$output/vectors-${isa}.log"
  fi
done
