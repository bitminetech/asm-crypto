#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-frobenius-status.json" "$output/checked-equal-bls-fp12-frobenius.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-frobenius-dependencies.json"
lake build +Proofs.BlsFp12FrobeniusEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12FrobeniusVectors.lean > "$output/bls-fp12-frobenius-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp12Frobenius.lean > "$output/bls-fp12-frobenius-axioms.log"
python3 -I tests/runner/check_bls_fp12_frobenius_linked_images.py > "$output/bls-fp12-frobenius-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12FrobeniusEqual "$output/bls-fp12-frobenius-axioms.log" > "$output/bls-fp12-frobenius-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-frobenius
