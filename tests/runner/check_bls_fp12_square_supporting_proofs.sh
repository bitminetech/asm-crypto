#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-square-status.json" "$output/checked-equal-bls-fp12-square.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-square-dependencies.json"
lake build +Proofs.BlsFp12SquareEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedBlsFp12Square.lean > "$output/bls-fp12-square-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp12SquareVectors.lean > "$output/bls-fp12-square-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp12Square.lean > "$output/bls-fp12-square-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12SquareEqual "$output/bls-fp12-square-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp12Square.ARMAmbient \
  --isa-module RISCV64 Proofs.BlsFp12Square.RISCVAmbient \
  --isa-module X86_64 Proofs.BlsFp12SquareEqual > "$output/bls-fp12-square-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp12Square.ARMFPCR \
  Crypto.BlsFp12Square.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp12-square-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp12_square_linked_images.py > "$output/bls-fp12-square-artifacts.json"
python3 -I tests/runner/test_bls_fp12_square_linked_images.py > "$output/bls-fp12-square-mutations.log"
lake env lean --run tests/runner/lean/GenerateBlsFp12Square.lean > "$output/bls-fp12-square-inputs.txt"
tests/runner/check_bls_fp12_square_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp12-square
