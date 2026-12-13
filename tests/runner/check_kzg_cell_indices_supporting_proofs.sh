#!/bin/sh
# Run with pinned Lean, all thirteen linked profiles and production vectors.
set -eu
cd "$(dirname "$0")/../.."
ulimit -s 524288
output=build/verification
stem=kzg-cell-indices
mkdir -p "$output"
rm -f "$output/$stem-status.json" "$output/checked-equal-$stem.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/$stem-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-cell-indices --output lean \
  --module-prefix Proofs.KzgCellIndices.Generated --check
lake build +Proofs.KzgCellIndices:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgCellIndices.lean > "$output/$stem-typed.log"
lake env lean --run tests/runner/lean/KzgCellIndicesVectors.lean > "$output/$stem-vectors.log"
lake env lean tests/runner/lean/CheckKzgCellIndices.lean > "$output/$stem-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgCellIndices "$output/$stem-axioms.log" \
  --isa-module ARM64 Proofs.KzgCellIndices.ARM64Baseline \
  --isa-module X86_64 Proofs.KzgCellIndices.X86Baseline \
  --isa-module RISCV64 Proofs.KzgCellIndices.RISCV64Baseline \
  --lean-thread-stack-kb 400000 > "$output/$stem-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckKzgCellIndicesBridge.lean > "$output/$stem-bridge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Reference.KzgCellIndices "$output/$stem-bridge-axioms.log" \
  --lean-thread-stack-kb 400000 > "$output/$stem-bridge-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_cell_indices_linked_images.py > "$output/$stem-artifacts.json"
python3 -I tests/runner/test_kzg_cell_indices_linked_mutations.py > "$output/$stem-mutations.log"
python3 -I tests/runner/test_kzg_cell_indices_native.py > "$output/$stem-direct.log"
(
  for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    variant=
    isa=$(echo "$profile" | cut -d- -f1)
    case "$profile" in *-sha) variant=-sha;; esac
    set --
    case "$isa" in arm64) set -- qemu-aarch64;; riscv64) set -- qemu-riscv64;; esac
    "$@" "build/linux-$isa/runner$variant" vectors kzg-official.bin kzg-generated.bin
  done
) > "$output/$stem-production.log"
python3 -I tests/runner/hmac_equal.py report --kzg-cell-indices
