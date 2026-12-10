#!/bin/sh
# Run with pinned Lean and LLVM and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-mul-status.json" "$output/checked-equal-bls-g1-mul.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-mul-dependencies.json"
python3 tests/runner/generate_bls_g1_mul_standard_sail.py --check > "$output/bls-g1-mul-sail-image.log"
lake build +Proofs.BlsG1MulEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG1Mul.lean > "$output/bls-g1-mul-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1Mul.lean > "$output/bls-g1-mul-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1MulEqual "$output/bls-g1-mul-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsG1Mul.ARMStandardAmbient \
  --isa-module RISCV64 Proofs.BlsG1Mul.RISCVStandardAmbient \
  --isa-module X86_64 Proofs.BlsG1MulEqual > "$output/bls-g1-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-mul
