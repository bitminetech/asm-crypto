#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-double-status.json" "$output/checked-equal-p256-point-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-double-dependencies.json"
lake build +Proofs.P256PointDoubleEqual:olean +Proofs.P256PointDouble.SailClaimAudit:olean +Proofs.P256PointDouble.EthLibBridge:olean
lake env lean --tstack=400000 tests/runner/lean/P256PointDoubleVectors.lean > "$output/p256-point-double-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointDoubleEthLib.lean > "$output/p256-point-double-ethlib-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointDouble.lean > "$output/p256-point-double-axioms.log"
python3 -I tests/runner/check_p256_point_double_linked_images.py > "$output/p256-point-double-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointDoubleEqual "$output/p256-point-double-axioms.log" \
  --isa-module ARM64 Proofs.P256PointDouble.ARMEqual \
  --isa-module X86_64 Proofs.P256PointDouble.X86Equal \
  --isa-module RISCV64 Proofs.P256PointDouble.RISCVEqual > "$output/p256-point-double-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PointDouble.EthLibBridge Crypto.P256.PointDouble.reference_eq_ethlib_double Crypto.P256.PointDouble.infinity_double Crypto.P256.PointDouble.zero_y_double > "$output/p256-point-double-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-double
