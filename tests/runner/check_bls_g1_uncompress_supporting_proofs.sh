#!/bin/sh
# Run with pinned Lean and LLVM and all thirteen target profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-uncompress-status.json" "$output/checked-equal-bls-g1-uncompress.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-uncompress-dependencies.json"
python3 tests/runner/generate_bls_g1_uncompress_sail.py --check > "$output/bls-g1-uncompress-sail-image.log"
lake build +Proofs.BlsG1UncompressEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG1Uncompress.lean > "$output/bls-g1-uncompress-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1Uncompress.lean > "$output/bls-g1-uncompress-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1UncompressEqual "$output/bls-g1-uncompress-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsG1Uncompress.ARMImageEqual \
  --isa-module RISCV64 Proofs.BlsG1Uncompress.RISCVImageEqual \
  --isa-module X86_64 Proofs.BlsG1Uncompress.X86ImageEqual > "$output/bls-g1-uncompress-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-uncompress
