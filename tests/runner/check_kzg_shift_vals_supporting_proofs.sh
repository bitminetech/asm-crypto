#!/bin/sh
# Run with pinned Lean, the thirteen linked profiles and the production vectors.
set -eu
cd "$(dirname "$0")/../.."
ulimit -s 524288
output=build/verification
stem=kzg-shift-vals
mkdir -p "$output"
rm -f "$output/$stem-status.json" "$output/checked-equal-$stem.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/$stem-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-shift-vals --output lean \
  --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgShiftVals:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgShiftVals.lean > "$output/$stem-typed.log"
lake env lean --tstack=400000 lean/Proofs/KzgShiftVals/Vectors.lean > "$output/$stem-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgShiftVals.lean > "$output/$stem-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgShiftVals "$output/$stem-axioms.log" \
  --isa-module ARM64 Proofs.KzgShiftVals.ARMEqual \
  --isa-module X86_64 Proofs.KzgShiftVals.X86Equal \
  --isa-module RISCV64 Proofs.KzgShiftVals.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/$stem-kernel.log" 2>&1
lake env lean --tstack=400000 tests/runner/lean/CheckKzgShiftValsBridge.lean > "$output/$stem-bridge-axioms.log"
(
  lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Reference.KzgShiftVals \
    Crypto.Kzg.ShiftVals.reference_from_residues
  lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgShiftVals.ARMEqual \
    Crypto.Kzg.ShiftVals.ARM64.kzg_shift_vals.fpcr_preserved
) > "$output/$stem-bridge-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_shift_vals_linked_images.py > "$output/$stem-artifacts.json"
python3 -I tests/runner/check_kzg_fr_mul_linked_images.py > "$output/$stem-fr-mul-neighbor.json"
python3 -I tests/runner/test_kzg_shift_vals_linked_mutations.py > "$output/$stem-mutations.log"
python3 -I tests/runner/test_kzg_shift_vals_native.py > "$output/$stem-direct.log"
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
python3 -I tests/runner/hmac_equal.py report --kzg-shift-vals
