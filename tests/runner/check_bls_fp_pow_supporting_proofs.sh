#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-pow-status.json" "$output/checked-equal-bls-fp-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-pow-dependencies.json"
lake build +Proofs.BlsFpPowEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpPowVectors.lean > "$output/bls-fp-pow-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpPow.lean > "$output/bls-fp-pow-axioms.log"
python3 -I tests/runner/check_bls_fp_pow_linked_images.py > "$output/bls-fp-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpPowEqual "$output/bls-fp-pow-axioms.log" > "$output/bls-fp-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-pow
