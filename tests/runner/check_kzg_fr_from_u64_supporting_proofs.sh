#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-u64-status.json" "$output/checked-equal-kzg-fr-from-u64.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-u64-dependencies.json"
lake build +Proofs.KzgFrFromU64:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgFrFromU64Vectors.lean > "$output/kzg-fr-from-u64-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrFromU64.lean > "$output/kzg-fr-from-u64-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_u64_linked_images.py > "$output/kzg-fr-from-u64-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromU64 "$output/kzg-fr-from-u64-axioms.log" > "$output/kzg-fr-from-u64-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-u64
