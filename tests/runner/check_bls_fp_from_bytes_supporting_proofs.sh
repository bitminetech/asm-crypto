#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-from-bytes-status.json" "$output/checked-equal-bls-fp-from-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-from-bytes-dependencies.json"
lake build +Proofs.BlsFpFromBytesEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsFpFromBytesVectors.lean > "$output/bls-fp-from-bytes-vectors.log"
lake env lean tests/runner/lean/CheckBlsFpFromBytes.lean > "$output/bls-fp-from-bytes-axioms.log"
python3 -I tests/runner/check_bls_fp_from_bytes_standard_images.py > "$output/bls-fp-from-bytes-artifacts.json"
python3 -I tests/runner/check_bls_fp_from_bytes_standard_images.py --accelerated > "$output/bls-fp-from-bytes-accelerated-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpFromBytesEqual "$output/bls-fp-from-bytes-axioms.log" > "$output/bls-fp-from-bytes-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-from-bytes
