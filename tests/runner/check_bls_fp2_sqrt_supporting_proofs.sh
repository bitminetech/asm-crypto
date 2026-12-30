#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sqrt-status.json" "$output/checked-equal-bls-fp2-sqrt.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sqrt-dependencies.json"
lake build +Proofs.BlsFp2SqrtEqual:olean +Proofs.BlsFp2Sqrt.SailClaimAudit:olean +Proofs.BlsFp2Sqrt.ARMFPCR:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2Sqrt.lean > "$output/bls-fp2-sqrt-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp2SqrtVectors.lean > "$output/bls-fp2-sqrt-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Sqrt.lean > "$output/bls-fp2-sqrt-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SqrtEqual "$output/bls-fp2-sqrt-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp2Sqrt.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp2Sqrt.RISCV64Equal \
  --isa-module X86_64 Proofs.BlsFp2Sqrt.X86_64Equal > "$output/bls-fp2-sqrt-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2Sqrt.ARMFPCR \
  Crypto.BlsFp2Sqrt.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp2-sqrt-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp2_sqrt_linked_images.py > "$output/bls-fp2-sqrt-artifacts.json"
python3 -I tests/runner/test_bls_fp2_sqrt_linked_images.py > "$output/bls-fp2-sqrt-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp2Sqrt.lean > "$output/bls-fp2-sqrt-inputs.txt"
tests/runner/check_bls_fp2_sqrt_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sqrt
