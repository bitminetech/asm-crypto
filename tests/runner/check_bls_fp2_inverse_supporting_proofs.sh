#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-inverse-status.json" "$output/checked-equal-bls-fp2-inverse.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-inverse-dependencies.json"
lake build +Proofs.BlsFp2InverseEqual:olean +Proofs.BlsFp2Inverse.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2Inverse.lean > "$output/bls-fp2-inverse-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp2InverseVectors.lean > "$output/bls-fp2-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Inverse.lean > "$output/bls-fp2-inverse-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2InverseEqual "$output/bls-fp2-inverse-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp2Inverse.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp2Inverse.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp2Inverse.X86Equal > "$output/bls-fp2-inverse-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2Inverse.ARMFPCR \
  Crypto.BlsFp2Inverse.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp2-inverse-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp2_inverse_linked_images.py > "$output/bls-fp2-inverse-artifacts.json"
python3 -I tests/runner/test_bls_fp2_inverse_linked_images.py > "$output/bls-fp2-inverse-mutations.log"
tests/runner/check_bls_fp2_inverse_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp2-inverse
