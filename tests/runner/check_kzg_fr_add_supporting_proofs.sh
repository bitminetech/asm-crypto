#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-add-status.json" "$output/checked-equal-kzg-fr-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-add-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-add --output lean --module-prefix Proofs.RISCV64.Generated --check
python3 -I tests/runner/test_kzg_fr_add_registration.py
lake build +Proofs.KzgFrAdd:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedKzgFrAdd.lean > "$output/kzg-fr-add-typed.log"
lake env lean tests/runner/lean/KzgFrAddVectors.lean > "$output/kzg-fr-add-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrAdd.lean > "$output/kzg-fr-add-axioms.log"
python3 -I tests/runner/check_kzg_fr_add_linked_images.py > "$output/kzg-fr-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrAdd "$output/kzg-fr-add-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrAdd.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrAdd.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrAdd.RISCVEqual > "$output/kzg-fr-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-add
