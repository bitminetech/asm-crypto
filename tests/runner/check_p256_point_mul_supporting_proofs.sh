#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-mul-status.json" "$output/checked-equal-p256-point-mul.json" \
  "$output/p256-point-mul-ethlib-axioms.log" "$output/p256-point-mul-ethlib-kernel.log"
python3 -I tests/runner/test_p256_point_mul_bridge_gate.py
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-mul-dependencies.json"
lake build +Proofs.P256PointMulEqual:olean +Proofs.SailClaimAudit:olean +Proofs.P256PointMul.EthLibBridge:olean
lake env lean --tstack=400000 tests/runner/lean/P256PointMulVectors.lean > "$output/p256-point-mul-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointMulEthLib.lean > "$output/p256-point-mul-ethlib-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointMul.lean > "$output/p256-point-mul-axioms.log"
python3 -I tests/runner/check_p256_point_mul_linked_images.py > "$output/p256-point-mul-artifacts.json"
# The linked scalar multiplication proofs require more kernel stack during empty-environment replay.
ulimit -s 1048576
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointMulEqual "$output/p256-point-mul-axioms.log" \
  --lean-thread-stack-kb 800000 \
  --isa-module ARM64 Proofs.P256PointMul.ARMEqual \
  --isa-module X86_64 Proofs.P256PointMul.X86Equal \
  --isa-module RISCV64 Proofs.P256PointMul.RISCVEqual > "$output/p256-point-mul-kernel.log" 2>&1
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointMul.EthLibBridge \
  "$output/p256-point-mul-ethlib-axioms.log" --lean-thread-stack-kb 800000 > "$output/p256-point-mul-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-mul
