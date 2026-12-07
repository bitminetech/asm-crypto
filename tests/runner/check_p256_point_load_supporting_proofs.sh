#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-load-status.json" "$output/checked-equal-p256-point-load.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-load-dependencies.json"
lake build +Proofs.P256PointLoadEqual:olean +Proofs.P256PointLoad.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/P256PointLoadVectors.lean > "$output/p256-point-load-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointLoad.lean > "$output/p256-point-load-axioms.log"
python3 -I tests/runner/check_p256_point_load_linked_images.py > "$output/p256-point-load-artifacts.json"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointLoadEqual "$output/p256-point-load-axioms.log" \
  --isa-module ARM64 Proofs.P256PointLoad.ARMEqual \
  --isa-module X86_64 Proofs.P256PointLoad.X86Equal \
  --isa-module RISCV64 Proofs.P256PointLoad.RISCVEqual > "$output/p256-point-load-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-load
