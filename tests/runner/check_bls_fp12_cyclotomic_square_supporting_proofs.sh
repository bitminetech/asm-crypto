#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-cyclotomic-square-status.json" "$output/checked-equal-bls-fp12-cyclotomic-square.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-cyclotomic-square-dependencies.json"
lake build +Proofs.BlsFp12CyclotomicSquareStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12CyclotomicSquareStandard.lean > "$output/bls-fp12-cyclotomic-square-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12CyclotomicSquareVectors.lean > "$output/bls-fp12-cyclotomic-square-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12CyclotomicSquare.lean > "$output/bls-fp12-cyclotomic-square-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12CyclotomicSquareStandardEqual "$output/bls-fp12-cyclotomic-square-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12CyclotomicSquareStandard.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12CyclotomicSquareStandard.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12CyclotomicSquareStandardEqual > "$output/bls-fp12-cyclotomic-square-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12CyclotomicSquareStandard.ARMFPCR \
  Crypto.BlsFp12CyclotomicSquareStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-cyclotomic-square-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_cyclotomic_square_standard_linked_images.py > "$output/bls-fp12-cyclotomic-square-artifacts.json"
python3 -I tests/runner/test_bls_fp12_cyclotomic_square_standard_linked_images.py > "$output/bls-fp12-cyclotomic-square-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12CyclotomicSquare.lean > "$output/bls-fp12-cyclotomic-square-inputs.txt"
tests/runner/check_bls_fp12_cyclotomic_square_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-cyclotomic-square
