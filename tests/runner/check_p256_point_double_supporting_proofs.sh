#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-double-status.json" "$output/checked-equal-p256-point-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-double-dependencies.json"
ulimit -s 524288
lake build +Proofs.P256PointDoubleEqual:olean +Proofs.SailClaimAudit:olean +Proofs.P256PointDouble.EthLibBridge:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256PointDoubleVectors.lean > "$output/p256-point-double-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointDoubleEthLib.lean > "$output/p256-point-double-ethlib-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointDouble.lean > "$output/p256-point-double-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PointDouble.lean
lake env leanchecker --fresh Proofs.P256PointDoubleEqual
prefix="$output/p256-point-double"
lake env lean --tstack=400000 --run tests/runner/lean/GenerateP256PointDouble.lean > "$prefix-inputs.txt"
python3 -I tests/runner/check_p256_point_double_vectors.py > "$prefix-direct.log"
python3 -I tests/runner/test_p256_projective_callers.py --operation double > "$prefix-mutations.log"
python3 -I tests/runner/check_p256_projective_trace.py --operation double > "$prefix-trace.log"
python3 -I tests/runner/check_p256_point_double_linked_images.py --all-profiles > "$output/p256-point-double-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointDoubleEqual "$output/p256-point-double-axioms.log" \
  --isa-module ARM64 Proofs.P256PointDouble.ARMEqual \
  --lean-thread-stack-kb 400000 \
  --isa-module RISCV64 Proofs.P256PointDouble.RISCVEqual --isa-module X86_64 Proofs.P256PointDouble.X86Equal > "$output/p256-point-double-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PointDouble.EthLibBridge Crypto.P256.PointDouble.reference_eq_ethlib_double Crypto.P256.PointDouble.infinity_double Crypto.P256.PointDouble.zero_y_double > "$output/p256-point-double-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-double
