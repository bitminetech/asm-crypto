#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g2-compress-status.json" "$output/checked-equal-bls-g2-compress.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-compress-dependencies.json"
lake build +Proofs.BlsG2CompressEqual:olean +Proofs.BlsG2Compress.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG2CompressVectors.lean > "$output/bls-g2-compress-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG2Compress.lean > "$output/bls-g2-compress-axioms.log"
python3 -I tests/runner/check_bls_g2_compress_linked_images.py > "$output/bls-g2-compress-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2CompressEqual "$output/bls-g2-compress-axioms.log" \
  --isa-module ARM64 Proofs.BlsG2Compress.ARMEqual \
  --isa-module X86_64 Proofs.BlsG2Compress.X86Equal \
  --isa-module RISCV64 Proofs.BlsG2Compress.RISCVEqual > "$output/bls-g2-compress-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g2-compress
