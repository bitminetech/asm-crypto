#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-canonical-status.json" "$output/checked-equal-kzg-fr-canonical.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-canonical-dependencies.json"
lake build +Proofs.KzgFrCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgFrCanonicalVectors.lean > "$output/kzg-fr-canonical-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrCanonical.lean > "$output/kzg-fr-canonical-axioms.log"
python3 -I tests/runner/check_kzg_fr_canonical_linked_images.py > "$output/kzg-fr-canonical-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrCanonicalEqual "$output/kzg-fr-canonical-axioms.log" > "$output/kzg-fr-canonical-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-canonical
