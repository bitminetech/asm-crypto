#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-inverse-status.json" "$output/checked-equal-bls-fp6-inverse.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-inverse-dependencies.json"
lake build +Proofs.BlsFp6InverseEqual:olean +Proofs.BlsFp6Inverse.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp6Inverse.lean > "$output/bls-fp6-inverse-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp6InverseVectors.lean > "$output/bls-fp6-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6Inverse.lean > "$output/bls-fp6-inverse-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6InverseEqual "$output/bls-fp6-inverse-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp6Inverse.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp6Inverse.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp6InverseEqual > "$output/bls-fp6-inverse-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp6Inverse.ARMFPCR \
  Crypto.BlsFp6Inverse.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp6-inverse-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp6_inverse_linked_images.py > "$output/bls-fp6-inverse-artifacts.json"
python3 -I tests/runner/test_bls_fp6_inverse_linked_images.py > "$output/bls-fp6-inverse-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp6Inverse.lean > "$output/bls-fp6-inverse-inputs.txt"
tests/runner/check_bls_fp6_inverse_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp6-inverse
