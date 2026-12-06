#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-digest-status.json" "$output/checked-equal-kzg-fr-from-digest.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-digest-dependencies.json"
lake build +Proofs.KzgFrFromDigest:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgFrFromDigestVectors.lean > "$output/kzg-fr-from-digest-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrFromDigest.lean > "$output/kzg-fr-from-digest-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_digest_linked_images.py > "$output/kzg-fr-from-digest-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromDigest "$output/kzg-fr-from-digest-axioms.log" > "$output/kzg-fr-from-digest-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-digest
