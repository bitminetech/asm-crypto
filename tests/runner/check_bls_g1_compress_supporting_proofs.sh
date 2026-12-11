#!/bin/sh
# Run with the pinned Lean toolchain and all seven baseline and six accelerated target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-compress-status.json" "$output/checked-equal-bls-g1-compress.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-compress-dependencies.json"
lake build +Proofs.BlsG1CompressEqual:olean +Proofs.BlsG1Compress.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG1CompressVectors.lean > "$output/bls-g1-compress-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG1CompressStandard.lean > "$output/bls-g1-compress-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1Compress.lean > "$output/bls-g1-compress-axioms.log"
python3 -I tests/runner/check_bls_g1_compress_linked_images.py > "$output/bls-g1-compress-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1CompressEqual "$output/bls-g1-compress-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG1Compress.ARMEqual \
    --isa-module X86_64 Proofs.BlsG1CompressEqual \
    --isa-module RISCV64 Proofs.BlsG1Compress.RISCVEqual > "$output/bls-g1-compress-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-compress
