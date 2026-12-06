#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/aes128-ghash-status.json" "$output/checked-equal-aes128-ghash.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/aes128-ghash-dependencies.json"
python3 -I tests/runner/test_aes128_ghash_registration.py > "$output/aes128-ghash-registration.log" 2>&1
lake build +Proofs.AES128GHASHEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/AES128GhashVectors.lean > "$output/aes128-ghash-vectors.log"
lake env lean tests/runner/lean/CheckAES128Ghash.lean > "$output/aes128-ghash-axioms.log"
python3 -I tests/runner/check_aes128_ghash_linked_images.py > "$output/aes128-ghash-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.AES128GHASHEqual "$output/aes128-ghash-axioms.log" > "$output/aes128-ghash-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --aes-ghash
