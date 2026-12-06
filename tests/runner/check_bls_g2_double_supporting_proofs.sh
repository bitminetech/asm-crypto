#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g2-double-status.json" "$output/checked-equal-bls-g2-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-double-dependencies.json"
lake build +Proofs.BlsG2DoubleEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsG2DoubleVectors.lean > "$output/bls-g2-double-vectors.log"
lake env lean tests/runner/lean/CheckBlsG2Double.lean > "$output/bls-g2-double-axioms.log"
python3 -I tests/runner/check_bls_g2_double_linked_images.py > "$output/bls-g2-double-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2DoubleEqual "$output/bls-g2-double-axioms.log" > "$output/bls-g2-double-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g2-double
