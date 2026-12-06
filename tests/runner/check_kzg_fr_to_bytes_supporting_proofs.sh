#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-to-bytes-status.json" "$output/checked-equal-kzg-fr-to-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-to-bytes-dependencies.json"
lake build +Proofs.KzgFrToBytes:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/KzgFrToBytesVectors.lean > "$output/kzg-fr-to-bytes-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrToBytes.lean > "$output/kzg-fr-to-bytes-axioms.log"
python3 -I tests/runner/check_kzg_fr_to_bytes_linked_images.py > "$output/kzg-fr-to-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrToBytes "$output/kzg-fr-to-bytes-axioms.log" > "$output/kzg-fr-to-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-to-bytes
