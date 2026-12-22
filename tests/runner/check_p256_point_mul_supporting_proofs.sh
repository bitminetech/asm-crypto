#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-mul-status.json" "$output/checked-equal-p256-point-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-mul-dependencies.json"
ulimit -s 524288
lake build +Proofs.P256PointMulEqual:olean +Proofs.SailClaimAudit:olean +Proofs.P256PointMul.EthLibBridge:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256PointMulVectors.lean > "$output/p256-point-mul-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointMulEthLib.lean > "$output/p256-point-mul-ethlib-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointMul.lean > "$output/p256-point-mul-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PointMul.lean
lake env leanchecker --fresh Proofs.P256PointMulEqual
prefix="$output/p256-point-mul"
lake env lean --tstack=400000 --run tests/runner/lean/GenerateP256PointMul.lean > "$prefix-inputs.txt"
python3 -I tests/runner/check_p256_point_mul_vectors.py > "$prefix-direct.log"
python3 -I tests/runner/test_p256_point_mul_callers.py > "$prefix-mutations.log"
python3 -I tests/runner/check_p256_projective_trace.py --operation mul > "$prefix-trace.log"
python3 -I tests/runner/check_p256_point_mul_linked_images.py --all-profiles > "$output/p256-point-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointMulEqual "$output/p256-point-mul-axioms.log" \
  --isa-module ARM64 Proofs.P256PointMul.ARMEqual \
  --lean-thread-stack-kb 400000 \
  --isa-module RISCV64 Proofs.P256PointMul.RISCVEqual --isa-module X86_64 Proofs.P256PointMul.X86Equal > "$output/p256-point-mul-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PointMul.EthLibBridge Crypto.P256.PointMul.reference_eq_ethlib_mulBits Crypto.P256.PointMul.reference_eq_ethlib_mul > "$output/p256-point-mul-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-mul
