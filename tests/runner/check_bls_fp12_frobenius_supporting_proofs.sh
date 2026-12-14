#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-frobenius-status.json" "$output/checked-equal-bls-fp12-frobenius.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-frobenius-dependencies.json"
lake build +Proofs.BlsFp12FrobeniusEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12Frobenius.lean > "$output/bls-fp12-frobenius-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12FrobeniusVectors.lean > "$output/bls-fp12-frobenius-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12Frobenius.lean > "$output/bls-fp12-frobenius-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12FrobeniusEqual "$output/bls-fp12-frobenius-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12Frobenius.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12Frobenius.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12FrobeniusEqual > "$output/bls-fp12-frobenius-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12Frobenius.ARMFPCR \
  Crypto.BlsFp12Frobenius.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-frobenius-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_frobenius_linked_images.py > "$output/bls-fp12-frobenius-artifacts.json"
python3 -I tests/runner/test_bls_fp12_frobenius_linked_images.py > "$output/bls-fp12-frobenius-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12Frobenius.lean > "$output/bls-fp12-frobenius-inputs.txt"
tests/runner/check_bls_fp12_frobenius_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-frobenius
