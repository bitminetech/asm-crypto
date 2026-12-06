#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-roots-of-unity-status.json" "$output/checked-equal-kzg-roots-of-unity.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-roots-of-unity-dependencies.json"
lake build +Proofs.KzgRootsOfUnity:olean +Proofs.SailClaimAudit:olean
lake env lean lean/Proofs/KzgRootsOfUnity/Vectors.lean > "$output/kzg-roots-of-unity-vectors.log"
lake env lean tests/runner/lean/CheckKzgRootsOfUnity.lean > "$output/kzg-roots-of-unity-axioms.log"
python3 -I tests/runner/check_kzg_roots_of_unity_linked_images.py > "$output/kzg-roots-of-unity-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgRootsOfUnity "$output/kzg-roots-of-unity-axioms.log" > "$output/kzg-roots-of-unity-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-roots-of-unity
