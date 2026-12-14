#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-mul-line-status.json" "$output/checked-equal-bls-fp12-mul-line.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-mul-line-dependencies.json"
lake build +Proofs.BlsFp12MulLineStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12MulLineStandard.lean > "$output/bls-fp12-mul-line-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12MulLineVectors.lean > "$output/bls-fp12-mul-line-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12MulLine.lean > "$output/bls-fp12-mul-line-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12MulLineStandardEqual "$output/bls-fp12-mul-line-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12MulLineStandard.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12MulLineStandard.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12MulLineStandardEqual > "$output/bls-fp12-mul-line-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12MulLineStandard.ARMFPCR \
  Crypto.BlsFp12MulLineStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-mul-line-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_mul_line_standard_linked_images.py > "$output/bls-fp12-mul-line-artifacts.json"
python3 -I tests/runner/test_bls_fp12_mul_line_standard_linked_images.py > "$output/bls-fp12-mul-line-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12MulLine.lean > "$output/bls-fp12-mul-line-inputs.txt"
tests/runner/check_bls_fp12_mul_line_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-mul-line
