#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-to-bytes-status.json" "$output/checked-equal-bls-fp-to-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-to-bytes-dependencies.json"
lake build +Proofs.BlsFpToBytesEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpToBytesVectors.lean > "$output/bls-fp-to-bytes-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpToBytes.lean > "$output/bls-fp-to-bytes-axioms.log"
python3 -I tests/runner/check_bls_fp_to_bytes_linked_images.py > "$output/bls-fp-to-bytes-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpToBytesEqual "$output/bls-fp-to-bytes-axioms.log" > "$output/bls-fp-to-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-to-bytes
