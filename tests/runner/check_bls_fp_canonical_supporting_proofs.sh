#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-canonical-status.json" "$output/checked-equal-bls-fp-canonical.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-canonical-dependencies.json"
lake build +Proofs.BlsFpCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpCanonicalVectors.lean > "$output/bls-fp-canonical-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpCanonical.lean > "$output/bls-fp-canonical-axioms.log"
python3 -I tests/runner/check_bls_fp_canonical_linked_images.py > "$output/bls-fp-canonical-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpCanonicalEqual "$output/bls-fp-canonical-axioms.log" > "$output/bls-fp-canonical-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-canonical
