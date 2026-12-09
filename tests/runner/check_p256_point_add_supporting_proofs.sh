#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-add-status.json" "$output/checked-equal-p256-point-add.json" \
  "$output/p256-point-add-ethlib-axioms.log" "$output/p256-point-add-ethlib-kernel.log"
python3 -I tests/runner/test_p256_point_add_bridge_gate.py
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-add-dependencies.json"
lake build +Proofs.P256PointAddEqual:olean +Proofs.P256PointAdd.SailClaimAudit:olean +Proofs.P256PointAdd.EthLibComplete:olean
lake env lean --tstack=400000 tests/runner/lean/P256PointAddVectors.lean > "$output/p256-point-add-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointAddEthLib.lean > "$output/p256-point-add-ethlib-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointAdd.lean > "$output/p256-point-add-axioms.log"
python3 -I tests/runner/check_p256_point_add_linked_images.py > "$output/p256-point-add-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointAddEqual "$output/p256-point-add-axioms.log" \
  --isa-module ARM64 Proofs.P256PointAdd.ARMEqual \
  --isa-module X86_64 Proofs.P256PointAdd.X86Equal \
  --isa-module RISCV64 Proofs.P256PointAdd.RISCVEqual > "$output/p256-point-add-kernel.log" 2>&1
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointAdd.EthLibComplete \
  "$output/p256-point-add-ethlib-axioms.log" --lean-thread-stack-kb 400000 > "$output/p256-point-add-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-add
