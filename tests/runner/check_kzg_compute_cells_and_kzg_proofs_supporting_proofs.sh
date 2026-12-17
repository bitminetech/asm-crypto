#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-compute-cells-and-kzg-proofs-status.json" "$output/checked-equal-kzg-compute-cells-and-kzg-proofs.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-compute-cells-and-kzg-proofs-dependencies.json"
lake build +Proofs.KzgComputeCellsAndKzgProofsEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgComputeCellsAndKzgProofs.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgComputeCellsAndKzgProofs.lean > "$output/kzg-compute-cells-and-kzg-proofs-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgComputeCellsAndKzgProofsVectors.lean > "$output/kzg-compute-cells-and-kzg-proofs-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgComputeCellsAndKzgProofs.lean > "$output/kzg-compute-cells-and-kzg-proofs-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgComputeCellsAndKzgProofsEqual "$output/kzg-compute-cells-and-kzg-proofs-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgComputeCellsAndKzgProofs.ARMEqual \
  --isa-module RISCV64 Proofs.KzgComputeCellsAndKzgProofs.RISCVEqual \
  --isa-module X86_64 Proofs.KzgComputeCellsAndKzgProofs.X86Equal > "$output/kzg-compute-cells-and-kzg-proofs-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgComputeCellsAndKzgProofs.ARMFPCR \
  Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64.execution_framed > "$output/kzg-compute-cells-and-kzg-proofs-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_compute_cells_and_kzg_proofs_linked_images.py > "$output/kzg-compute-cells-and-kzg-proofs-artifacts.json"
python3 -I tests/runner/test_kzg_compute_cells_and_kzg_proofs_linked_mutations.py > "$output/kzg-compute-cells-and-kzg-proofs-mutations.log"
tests/runner/check_kzg_compute_cells_and_kzg_proofs_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-compute-cells-and-kzg-proofs
