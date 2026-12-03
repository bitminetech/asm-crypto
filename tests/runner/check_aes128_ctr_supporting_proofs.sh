#!/bin/sh
# Run with the pinned Lean toolchain, all seven target builds and the generated vectors.
set -eu
cd "$(dirname "$0")/../.."
vectors=${1:?AES-128-CTR vector directory is required}
output=build/verification
mkdir -p "$output"
rm -f "$output/aes128-ctr-status.json" "$output/checked-equal-aes128-ctr.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/aes128-ctr-dependencies.json"
lake build +Proofs.AES128CTR:olean +Proofs.SailClaimAudit:olean
lake env lean --run tests/runner/lean/AES128CTRVectors.lean \
  "$vectors/aes-kat.bin" "$vectors/aes-ctr-generated.bin" > "$output/aes128-ctr-vectors.log"
lake env lean tests/runner/lean/CheckAES128CTR.lean > "$output/aes128-ctr-axioms.log"
echo "Replaying all six AES-128-CTR statements and their imports in a fresh kernel"
lake env leanchecker --fresh Proofs.AES128CTR > "$output/aes128-ctr-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ctr
