#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-status.json" "$output/checked-equal-bls-fp2-mul.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-dependencies.json"
python3 -I tests/runner/generate_bls_fp2_mul_standard_sail.py --check > "$output/bls-fp2-mul-sail-image.log"
lake build +Proofs.BlsFp2MulStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2MulStandard.lean > "$output/bls-fp2-mul-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp2MulStandardVectors.lean > "$output/bls-fp2-mul-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Mul.lean > "$output/bls-fp2-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulStandardEqual "$output/bls-fp2-mul-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp2MulStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp2MulStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp2MulStandard.X86Equal > "$output/bls-fp2-mul-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2MulStandard.ARMEqual \
  Crypto.BlsFp2MulStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp2-mul-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp2_mul_standard_linked_images.py > "$output/bls-fp2-mul-artifacts.json"
python3 -I tests/runner/test_bls_fp2_mul_standard_linked_images.py > "$output/bls-fp2-mul-mutations.log"
tests/runner/check_bls_fp2_mul_standard_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul
