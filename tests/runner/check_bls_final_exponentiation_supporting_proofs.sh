#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-final-exponentiation-status.json" "$output/checked-equal-bls-final-exponentiation.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-final-exponentiation-dependencies.json"
lake build +Proofs.BlsFinalExponentiationEqual:olean +Proofs.BlsFinalExponentiation.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFinalExponentiation.lean > "$output/bls-final-exponentiation-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFinalExponentiationVectors.lean > "$output/bls-final-exponentiation-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFinalExponentiation.lean > "$output/bls-final-exponentiation-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFinalExponentiationEqual "$output/bls-final-exponentiation-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFinalExponentiation.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFinalExponentiation.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFinalExponentiation.X86Equal > "$output/bls-final-exponentiation-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFinalExponentiation.ARMFPCR \
  Crypto.BlsFinalExponentiation.ARM64.FramedSchedule.preservesFPCR > "$output/bls-final-exponentiation-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_final_exponentiation_linked_images.py > "$output/bls-final-exponentiation-artifacts.json"
python3 -I tests/runner/test_bls_final_exponentiation_linked_images.py > "$output/bls-final-exponentiation-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFinalExponentiation.lean > "$output/bls-final-exponentiation-inputs.txt"
tests/runner/check_bls_final_exponentiation_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-final-exponentiation
