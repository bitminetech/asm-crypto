#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-add-status.json" "$output/checked-equal-p256-point-add.json"
python3 -I tests/runner/test_p256_point_add_bridge_gate.py
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-add-dependencies.json"
ulimit -s 524288
lake build +Proofs.P256PointAddEqual:olean +Proofs.SailClaimAudit:olean +Proofs.P256PointAdd.EthLibComplete:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256PointAddVectors.lean > "$output/p256-point-add-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointAddEthLib.lean > "$output/p256-point-add-ethlib-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointAdd.lean > "$output/p256-point-add-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PointAdd.lean
lake env leanchecker --fresh Proofs.P256PointAddEqual
prefix="$output/p256-point-add"
lake env lean --tstack=400000 --run tests/runner/lean/GenerateP256PointAdd.lean > "$prefix-inputs.txt"
python3 -I tests/runner/check_p256_point_add_vectors.py > "$prefix-direct.log"
python3 -I tests/runner/test_p256_projective_callers.py --operation add > "$prefix-mutations.log"
python3 -I tests/runner/check_p256_projective_trace.py --operation add > "$prefix-trace.log"
python3 -I tests/runner/check_p256_point_add_linked_images.py --all-profiles > "$output/p256-point-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointAddEqual "$output/p256-point-add-axioms.log" \
  --isa-module ARM64 Proofs.P256PointAdd.ARMEqual \
  --lean-thread-stack-kb 400000 \
  --isa-module RISCV64 Proofs.P256PointAdd.RISCVEqual --isa-module X86_64 Proofs.P256PointAdd.X86Equal > "$output/p256-point-add-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PointAdd.EthLibComplete Crypto.P256.PointAdd.reference_eq_ethlib_add Crypto.P256.PointAdd.zero_tuple_add_finite_counterexample > "$output/p256-point-add-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-add
