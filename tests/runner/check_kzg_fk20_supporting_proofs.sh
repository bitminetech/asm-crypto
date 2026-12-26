#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fk20-status.json" "$output/checked-equal-kzg-fk20.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fk20-dependencies.json"
lake build +Proofs.KzgFk20Equal:olean +Proofs.KzgFk20.Reference:olean +Proofs.SailClaimAudit:olean +Proofs.KzgFk20.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgFk20.lean > "$output/kzg-fk20-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgFk20Vectors.lean > "$output/kzg-fk20-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgFk20.lean > "$output/kzg-fk20-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFk20Equal "$output/kzg-fk20-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgFk20.ARMEqual \
  --isa-module RISCV64 Proofs.KzgFk20.RISCVEqual \
  --isa-module X86_64 Proofs.KzgFk20.X86Equal \
    --extra-isa-claim ARM64 Proofs.KzgFk20.ARMFPCR Crypto.Kzg.Fk20.ARM64.FramedSchedule.preservesFPCR \
    --extra-isa-claim ARM64 Proofs.KzgFk20.ARMFPCR Crypto.Kzg.Fk20.ARM64.referenceWithFPCR \
    --extra-isa-claim ARM64 Proofs.KzgFk20.ARMFPCR Crypto.Kzg.Fk20.ARM64.execution_framed \
    --extra-output "$output/kzg-fk20-fpcr-kernel.log" > "$output/kzg-fk20-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_fk20_linked_images.py > "$output/kzg-fk20-artifacts.json"
python3 -I tests/runner/test_kzg_fk20_linked_mutations.py > "$output/kzg-fk20-mutations.log"
tests/runner/check_kzg_fk20_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-fk20
