#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-canonical-status.json" "$output/checked-equal-kzg-fr-canonical.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-canonical-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-canonical --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgFrCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgFrCanonical.lean > "$output/kzg-fr-canonical-typed.log"
lake env lean --tstack=400000 tests/runner/lean/KzgFrCanonicalVectors.lean > "$output/kzg-fr-canonical-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgFrCanonical.lean > "$output/kzg-fr-canonical-axioms.log"
python3 -I tests/runner/check_kzg_fr_canonical_linked_images.py > "$output/kzg-fr-canonical-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrCanonicalEqual "$output/kzg-fr-canonical-axioms.log" \
  --isa-module ARM64 Proofs.KzgFrCanonical.ARMEqual \
  --isa-module X86_64 Proofs.KzgFrCanonical.X86Equal \
  --isa-module RISCV64 Proofs.KzgFrCanonical.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-fr-canonical-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-canonical
