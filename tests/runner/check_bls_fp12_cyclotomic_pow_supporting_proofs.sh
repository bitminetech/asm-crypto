#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp12-cyclotomic-pow-status.json" "$output/checked-equal-bls-fp12-cyclotomic-pow.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp12-cyclotomic-pow-dependencies.json"
lake build +Proofs.BlsFp12CyclotomicPowEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFp12CyclotomicPowVectors.lean > "$output/bls-fp12-cyclotomic-pow-vectors.log"
lake env lean tests/runner/lean/CheckBlsFp12CyclotomicPow.lean > "$output/bls-fp12-cyclotomic-pow-axioms.log"
python3 -I tests/runner/check_bls_fp12_cyclotomic_pow_linked_images.py > "$output/bls-fp12-cyclotomic-pow-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp12CyclotomicPowEqual "$output/bls-fp12-cyclotomic-pow-axioms.log" > "$output/bls-fp12-cyclotomic-pow-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp12-cyclotomic-pow
