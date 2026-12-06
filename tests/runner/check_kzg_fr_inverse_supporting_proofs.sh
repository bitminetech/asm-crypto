#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-inverse-status.json" "$output/checked-equal-kzg-fr-inverse.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-inverse-dependencies.json"
lake build +Proofs.KzgFrInverse:olean +Proofs.SailClaimAudit:olean
lake env lean lean/Proofs/KzgFrInverse/Vectors.lean > "$output/kzg-fr-inverse-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrInverse.lean > "$output/kzg-fr-inverse-axioms.log"
python3 -I tests/runner/check_kzg_fr_inverse_linked_images.py > "$output/kzg-fr-inverse-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrInverse "$output/kzg-fr-inverse-axioms.log" > "$output/kzg-fr-inverse-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-inverse
