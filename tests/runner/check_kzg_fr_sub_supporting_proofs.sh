#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-sub-status.json" "$output/checked-equal-kzg-fr-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-sub-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-sub --output lean --module-prefix Proofs.RISCV64.Generated --check
python3 -I tests/runner/test_kzg_fr_sub_registration.py
lake build +Proofs.KzgFrSub:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedKzgFrSub.lean > "$output/kzg-fr-sub-typed.log"
lake env lean tests/runner/lean/KzgFrSubVectors.lean > "$output/kzg-fr-sub-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrSub.lean > "$output/kzg-fr-sub-axioms.log"
python3 -I tests/runner/check_kzg_fr_sub_linked_images.py > "$output/kzg-fr-sub-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrSub "$output/kzg-fr-sub-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrSub.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrSub.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrSub.RISCVEqual > "$output/kzg-fr-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-sub
