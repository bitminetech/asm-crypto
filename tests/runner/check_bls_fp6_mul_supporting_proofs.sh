#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-mul-status.json" "$output/checked-equal-bls-fp6-mul.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-mul-dependencies.json"
lake build +Proofs.BlsFp6MulStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp6MulStandard.lean > "$output/bls-fp6-mul-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp6MulVectors.lean > "$output/bls-fp6-mul-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6Mul.lean > "$output/bls-fp6-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6MulStandardEqual "$output/bls-fp6-mul-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp6MulStandard.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp6MulStandard.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp6MulStandardEqual > "$output/bls-fp6-mul-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp6MulStandard.ARMFPCR \
  Crypto.BlsFp6MulStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp6-mul-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp6_mul_standard_linked_images.py > "$output/bls-fp6-mul-artifacts.json"
python3 -I tests/runner/test_bls_fp6_mul_linked_images.py > "$output/bls-fp6-mul-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp6Mul.lean > "$output/bls-fp6-mul-inputs.txt"
tests/runner/check_bls_fp6_mul_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp6-mul
