#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-u64-status.json" "$output/checked-equal-kzg-fr-from-u64.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-u64-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-from-u64 --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrFromU64:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrFromU64.lean > "$output/kzg-fr-from-u64-typed.log"
lake env lean --tstack=400000 tests/runner/lean/KzgFrFromU64Vectors.lean > "$output/kzg-fr-from-u64-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrFromU64.lean > "$output/kzg-fr-from-u64-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_u64_linked_images.py > "$output/kzg-fr-from-u64-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromU64 "$output/kzg-fr-from-u64-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrFromU64.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrFromU64.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrFromU64.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-from-u64-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-u64
