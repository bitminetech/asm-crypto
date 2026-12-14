#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-cyclotomic-pow-status.json" "$output/checked-equal-bls-fp12-cyclotomic-pow.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-cyclotomic-pow-dependencies.json"
lake build +Proofs.BlsFp12CyclotomicPowEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12CyclotomicPow.lean > "$output/bls-fp12-cyclotomic-pow-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12CyclotomicPowVectors.lean > "$output/bls-fp12-cyclotomic-pow-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12CyclotomicPow.lean > "$output/bls-fp12-cyclotomic-pow-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12CyclotomicPowEqual "$output/bls-fp12-cyclotomic-pow-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12CyclotomicPow.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12CyclotomicPow.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12CyclotomicPow.X86Ambient > "$output/bls-fp12-cyclotomic-pow-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12CyclotomicPow.ARMFPCR \
  Crypto.BlsFp12CyclotomicPow.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-cyclotomic-pow-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py > "$output/bls-fp12-cyclotomic-pow-artifacts.json"
python3 -I tests/runner/test_bls_fp12_cyclotomic_pow_linked_images.py > "$output/bls-fp12-cyclotomic-pow-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12CyclotomicPow.lean > "$output/bls-fp12-cyclotomic-pow-inputs.txt"
tests/runner/check_bls_fp12_cyclotomic_pow_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-cyclotomic-pow
