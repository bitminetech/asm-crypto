#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-g1-lincomb-status.json" "$output/checked-equal-kzg-g1-lincomb.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-g1-lincomb-dependencies.json"
lake build +Proofs.KzgG1LincombEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgG1Lincomb.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgG1Lincomb.lean > "$output/kzg-g1-lincomb-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgG1LincombVectors.lean > "$output/kzg-g1-lincomb-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgG1Lincomb.lean > "$output/kzg-g1-lincomb-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgG1LincombEqual "$output/kzg-g1-lincomb-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgG1Lincomb.ARMEqual \
  --isa-module RISCV64 Proofs.KzgG1Lincomb.RISCVEqual \
  --isa-module X86_64 Proofs.KzgG1Lincomb.X86Equal > "$output/kzg-g1-lincomb-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgG1Lincomb.ARMFPCR \
  Crypto.Kzg.G1Lincomb.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.G1Lincomb.ARM64.referenceWithFPCR Crypto.Kzg.G1Lincomb.ARM64.pairedWithFPCR > "$output/kzg-g1-lincomb-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_g1_lincomb_linked_images.py > "$output/kzg-g1-lincomb-artifacts.json"
python3 -I tests/runner/test_kzg_g1_lincomb_linked_mutations.py > "$output/kzg-g1-lincomb-mutations.log"
tests/runner/check_kzg_g1_lincomb_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-g1-lincomb
