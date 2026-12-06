#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-blob-to-poly-status.json" "$output/checked-equal-kzg-blob-to-poly.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-blob-to-poly-dependencies.json"
lake build +Proofs.KzgBlobToPoly:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgBlobToPolyVectors.lean > "$output/kzg-blob-to-poly-vectors.log"
lake env lean tests/runner/lean/CheckKzgBlobToPoly.lean > "$output/kzg-blob-to-poly-axioms.log"
python3 -I tests/runner/check_kzg_blob_to_poly_linked_images.py > "$output/kzg-blob-to-poly-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgBlobToPoly "$output/kzg-blob-to-poly-axioms.log" > "$output/kzg-blob-to-poly-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-blob-to-poly
