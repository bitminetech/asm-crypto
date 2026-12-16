#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-cells-status.json" "$output/checked-equal-kzg-compute-cells.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-cells-dependencies.json"
lake build +Proofs.KzgComputeCellsEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeCells.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeCells.lean > "$output/kzg-compute-cells-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeCellsVectors.lean > "$output/kzg-compute-cells-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeCells.lean > "$output/kzg-compute-cells-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeCellsEqual "$output/kzg-compute-cells-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeCells.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeCells.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeCells.X86Equal > "$output/kzg-compute-cells-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeCells.ARMFPCR \
  Crypto.Kzg.ComputeCells.ARM64.execution_framed > "$output/kzg-compute-cells-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_cells_linked_images.py > "$output/kzg-compute-cells-artifacts.json"
python3 -I tests/runner/test_kzg_compute_cells_linked_mutations.py > "$output/kzg-compute-cells-mutations.log"
tests/runner/check_kzg_compute_cells_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-cells
