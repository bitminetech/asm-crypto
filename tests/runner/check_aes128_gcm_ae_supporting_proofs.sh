#!/bin/sh
# Check the AES-128-GCM seal claim against all seven target builds.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/aes128-gcm-ae-status.json" "$output/checked-equal-aes128-gcm-ae.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/aes128-gcm-ae-dependencies.json"
lake build +Proofs.AES128GCMAEEqual:olean
lake env lean tests/runner/lean/AES128GCMAEVectors.lean > "$output/aes128-gcm-ae-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckAES128GCMAE.lean > "$output/aes128-gcm-ae-axioms.log"
python3 -I tests/runner/check_aes128_gcm_ae_linked_images.py > "$output/aes128-gcm-ae-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py --lean-thread-stack-kb 400000 Proofs.AES128GCMAEEqual "$output/aes128-gcm-ae-axioms.log" > "$output/aes128-gcm-ae-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --aes-gcm-ae
