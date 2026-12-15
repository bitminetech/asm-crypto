#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-batch-inverse-status.json" "$output/checked-equal-kzg-batch-inverse.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-batch-inverse-dependencies.json"
lake build +Proofs.KzgBatchInverseEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgBatchInverse.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgBatchInverse.lean > "$output/kzg-batch-inverse-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgBatchInverseVectors.lean > "$output/kzg-batch-inverse-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgBatchInverse.lean > "$output/kzg-batch-inverse-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBatchInverseEqual "$output/kzg-batch-inverse-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgBatchInverse.ARMEqual \
  --isa-module RISCV64 Proofs.KzgBatchInverse.RISCVEqual \
  --isa-module X86_64 Proofs.KzgBatchInverse.X86Equal > "$output/kzg-batch-inverse-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgBatchInverse.ARMFPCR \
  Crypto.Kzg.BatchInverse.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.BatchInverse.ARM64.referenceWithFPCR Crypto.Kzg.BatchInverse.ARM64.pairedWithFPCR > "$output/kzg-batch-inverse-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_batch_inverse_linked_images.py > "$output/kzg-batch-inverse-artifacts.json"
python3 -I tests/runner/test_kzg_batch_inverse_linked_mutations.py > "$output/kzg-batch-inverse-mutations.log"
tests/runner/check_kzg_batch_inverse_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-batch-inverse
