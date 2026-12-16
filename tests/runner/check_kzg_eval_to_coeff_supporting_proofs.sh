#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-eval-to-coeff-status.json" "$output/checked-equal-kzg-eval-to-coeff.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-eval-to-coeff-dependencies.json"
lake build +Proofs.KzgEvalToCoeffEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgEvalToCoeff.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgEvalToCoeff.lean > "$output/kzg-eval-to-coeff-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgEvalToCoeffVectors.lean > "$output/kzg-eval-to-coeff-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgEvalToCoeff.lean > "$output/kzg-eval-to-coeff-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgEvalToCoeffEqual "$output/kzg-eval-to-coeff-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgEvalToCoeff.ARMEqual \
  --isa-module RISCV64 Proofs.KzgEvalToCoeff.RISCVEqual \
  --isa-module X86_64 Proofs.KzgEvalToCoeff.X86Equal > "$output/kzg-eval-to-coeff-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgEvalToCoeff.ARMFPCR \
  Crypto.Kzg.EvalToCoeff.ARM64.execution_framed > "$output/kzg-eval-to-coeff-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_eval_to_coeff_linked_images.py > "$output/kzg-eval-to-coeff-artifacts.json"
python3 -I tests/runner/test_kzg_eval_to_coeff_linked_mutations.py > "$output/kzg-eval-to-coeff-mutations.log"
tests/runner/check_kzg_eval_to_coeff_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-eval-to-coeff
