#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-inverse-status.json" "$output/checked-equal-bls-fp12-inverse.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-inverse-dependencies.json"
lake build +Proofs.BlsFp12InverseEqual:olean +Proofs.BlsFp12Inverse.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12Inverse.lean > "$output/bls-fp12-inverse-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12InverseVectors.lean > "$output/bls-fp12-inverse-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12Inverse.lean > "$output/bls-fp12-inverse-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12InverseEqual "$output/bls-fp12-inverse-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12Inverse.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12Inverse.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12InverseEqual > "$output/bls-fp12-inverse-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12Inverse.ARMFPCR \
  Crypto.BlsFp12Inverse.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-inverse-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_inverse_linked_images.py > "$output/bls-fp12-inverse-artifacts.json"
python3 -I tests/runner/test_bls_fp12_inverse_linked_images.py > "$output/bls-fp12-inverse-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12Inverse.lean > "$output/bls-fp12-inverse-inputs.txt"
tests/runner/check_bls_fp12_inverse_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-inverse
