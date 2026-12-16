#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-evaluate-status.json" "$output/checked-equal-kzg-evaluate.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-evaluate-dependencies.json"
lake build +Proofs.KzgEvaluateEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgEvaluate.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgEvaluate.lean > "$output/kzg-evaluate-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgEvaluateVectors.lean > "$output/kzg-evaluate-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgEvaluate.lean > "$output/kzg-evaluate-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgEvaluateEqual "$output/kzg-evaluate-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgEvaluate.ARMEqual \
  --isa-module RISCV64 Proofs.KzgEvaluate.RISCVEqual \
  --isa-module X86_64 Proofs.KzgEvaluate.X86Equal > "$output/kzg-evaluate-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgEvaluate.ARMFPCR \
  Crypto.Kzg.Evaluate.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.Evaluate.ARM64.referenceWithFPCR Crypto.Kzg.Evaluate.ARM64.pairedWithFPCR > "$output/kzg-evaluate-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_evaluate_linked_images.py > "$output/kzg-evaluate-artifacts.json"
python3 -I tests/runner/test_kzg_evaluate_linked_mutations.py > "$output/kzg-evaluate-mutations.log"
tests/runner/check_kzg_evaluate_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-evaluate
