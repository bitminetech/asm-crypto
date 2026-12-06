#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-from-bytes-status.json" "$output/checked-equal-kzg-fr-from-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-from-bytes-dependencies.json"
lake build +Proofs.KzgFrFromBytes:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgFrFromBytesVectors.lean > "$output/kzg-fr-from-bytes-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrFromBytes.lean > "$output/kzg-fr-from-bytes-axioms.log"
python3 -I tests/runner/check_kzg_fr_from_bytes_linked_images.py > "$output/kzg-fr-from-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrFromBytes "$output/kzg-fr-from-bytes-axioms.log" > "$output/kzg-fr-from-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-from-bytes
