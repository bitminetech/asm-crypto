#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-square-status.json" "$output/checked-equal-bls-fp2-square.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-square-dependencies.json"
python3 -I tests/runner/generate_bls_fp2_square_standard_sail.py --check > "$output/bls-fp2-square-sail-image.log"
lake build +Proofs.BlsFp2SquareStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2SquareStandard.lean > "$output/bls-fp2-square-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp2SquareVectors.lean > "$output/bls-fp2-square-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2Square.lean > "$output/bls-fp2-square-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2SquareStandardEqual "$output/bls-fp2-square-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp2SquareStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp2SquareStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp2SquareStandard.X86Equal > "$output/bls-fp2-square-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp2SquareStandard.ARMFPCR \
  Crypto.BlsFp2SquareStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp2-square-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp2_square_standard_linked_images.py > "$output/bls-fp2-square-artifacts.json"
python3 -I tests/runner/test_bls_fp2_square_standard_linked_images.py > "$output/bls-fp2-square-mutations.log"
tests/runner/check_bls_fp2_square_standard_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp2-square
