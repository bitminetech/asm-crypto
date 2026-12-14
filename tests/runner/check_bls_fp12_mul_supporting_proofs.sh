#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-mul-status.json" "$output/checked-equal-bls-fp12-mul.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-mul-dependencies.json"
lake build +Proofs.BlsFp12MulStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12MulStandard.lean > "$output/bls-fp12-mul-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12MulVectors.lean > "$output/bls-fp12-mul-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12Mul.lean > "$output/bls-fp12-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12MulStandardEqual "$output/bls-fp12-mul-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12MulStandard.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12MulStandard.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12MulStandardEqual > "$output/bls-fp12-mul-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12MulStandard.ARMFPCR \
  Crypto.BlsFp12MulStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-mul-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_mul_standard_linked_images.py > "$output/bls-fp12-mul-artifacts.json"
python3 -I tests/runner/test_bls_fp12_mul_standard_linked_images.py > "$output/bls-fp12-mul-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12Mul.lean > "$output/bls-fp12-mul-inputs.txt"
tests/runner/check_bls_fp12_mul_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-mul
