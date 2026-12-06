#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-pow-status.json" "$output/checked-equal-kzg-fr-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-pow-dependencies.json"
lake build +Proofs.KzgFrPow:olean +Proofs.SailClaimAudit:olean
lake env lean lean/Proofs/KzgFrPow/Vectors.lean > "$output/kzg-fr-pow-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrPow.lean > "$output/kzg-fr-pow-axioms.log"
python3 -I tests/runner/check_kzg_fr_inverse_linked_images.py > "$output/kzg-fr-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrPow "$output/kzg-fr-pow-axioms.log" > "$output/kzg-fr-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-pow
