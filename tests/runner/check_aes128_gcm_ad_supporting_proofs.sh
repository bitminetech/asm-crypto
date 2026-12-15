#!/bin/sh
# Check the AES-128-GCM open claim against all seven target builds.
set -eu
ulimit -s 524288
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/aes128-gcm-ad-status.json" "$output/checked-equal-aes128-gcm-ad.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/aes128-gcm-ad-dependencies.json"
lake build +Proofs.AES128GCMADEqual:olean
lake env lean tests/runner/lean/AES128GCMADVectors.lean > "$output/aes128-gcm-ad-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckAES128GCMAD.lean > "$output/aes128-gcm-ad-axioms.log"
python3 -I tests/runner/check_aes128_gcm_ae_linked_images.py --open > "$output/aes128-gcm-ad-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py --lean-thread-stack-kb 400000 Proofs.AES128GCMADEqual "$output/aes128-gcm-ad-axioms.log" \
  --isa-module ARM64 Proofs.AES128GCMAD.ARMEqual \
  --isa-module X86_64 Proofs.AES128GCMAD.X86Equal \
  --isa-module RISCV64 Proofs.AES128GCMAD.RISCVEqual > "$output/aes128-gcm-ad-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --aes-gcm-ad
