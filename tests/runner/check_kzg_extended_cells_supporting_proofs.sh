#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-extended-cells-status.json" "$output/checked-equal-kzg-extended-cells.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-extended-cells-dependencies.json"
lake build +Proofs.KzgExtendedCellsEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgExtendedCells.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgExtendedCells.lean > "$output/kzg-extended-cells-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgExtendedCellsVectors.lean > "$output/kzg-extended-cells-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgExtendedCells.lean > "$output/kzg-extended-cells-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgExtendedCellsEqual "$output/kzg-extended-cells-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgExtendedCells.ARMEqual \
  --isa-module RISCV64 Proofs.KzgExtendedCells.RISCVEqual \
  --isa-module X86_64 Proofs.KzgExtendedCells.X86Equal > "$output/kzg-extended-cells-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgExtendedCells.ARMFPCR \
  Crypto.Kzg.ExtendedCells.ARM64.execution_framed > "$output/kzg-extended-cells-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_extended_cells_linked_images.py > "$output/kzg-extended-cells-artifacts.json"
python3 -I tests/runner/test_kzg_extended_cells_linked_mutations.py > "$output/kzg-extended-cells-mutations.log"
tests/runner/check_kzg_extended_cells_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-extended-cells
