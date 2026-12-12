#!/bin/sh
# Use the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-blob-to-poly-status.json" "$output/checked-equal-kzg-blob-to-poly.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-blob-to-poly-dependencies.json"
lake build +Proofs.KzgBlobToPoly:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgBlobToPoly.lean > "$output/kzg-blob-to-poly-typed.log"
lake env lean --tstack=400000 lean/Proofs/KzgBlobToPoly/Vectors.lean > "$output/kzg-blob-to-poly-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgBlobToPoly.lean > "$output/kzg-blob-to-poly-axioms.log"
python3 -I tests/runner/check_kzg_blob_to_poly_linked_images.py > "$output/kzg-blob-to-poly-artifacts.json"
python3 -I tests/runner/test_kzg_blob_to_poly_linked_mutations.py > "$output/kzg-blob-to-poly-mutations.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBlobToPoly "$output/kzg-blob-to-poly-axioms.log" \
  --isa-module ARM64 Proofs.KzgBlobToPoly.ARMEqual \
  --isa-module X86_64 Proofs.KzgBlobToPoly.X86Equal \
  --isa-module RISCV64 Proofs.KzgBlobToPoly.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-blob-to-poly-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-blob-to-poly
