#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g2-add-status.json" "$output/checked-equal-bls-g2-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-add-dependencies.json"
lake build +Proofs.BlsG2AddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsG2AddVectors.lean > "$output/bls-g2-add-vectors.log"
lake env lean tests/runner/lean/CheckBlsG2Add.lean > "$output/bls-g2-add-axioms.log"
python3 -I tests/runner/check_bls_g2_add_linked_images.py > "$output/bls-g2-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2AddEqual "$output/bls-g2-add-axioms.log" > "$output/bls-g2-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g2-add
