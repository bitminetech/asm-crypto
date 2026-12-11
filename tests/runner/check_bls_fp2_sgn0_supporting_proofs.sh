#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-sgn0-status.json" "$output/checked-equal-bls-fp2-sgn0.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-sgn0-dependencies.json"
lake build +Proofs.BlsFp2Sgn0Equal:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp2Sgn0Vectors.lean > "$output/bls-fp2-sgn0-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsFp2Sgn0.lean
python3 tests/runner/generate_bls_fp2_sgn0_sail.py --check
lake env lean tests/runner/lean/CheckBlsFp2Sgn0.lean > "$output/bls-fp2-sgn0-axioms.log"
python3 -I tests/runner/check_bls_fp2_sgn0_linked_images.py > "$output/bls-fp2-sgn0-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2Sgn0Equal "$output/bls-fp2-sgn0-axioms.log" > "$output/bls-fp2-sgn0-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-sgn0
