#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the P-256 vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-load-status.json" "$output/checked-equal-p256-point-load.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-load-dependencies.json"
lake build +Proofs.P256PointLoadEqual:olean +Proofs.P256PointLoad.SailClaimAudit:olean
lake env leanchecker --fresh Proofs.P256PointLoadEqual
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PointLoad.lean > "$output/p256-point-load-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256PointLoadVectors.lean > "$output/p256-point-load-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointLoad.lean > "$output/p256-point-load-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointLoadEqual "$output/p256-point-load-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.P256PointLoad.ARMEqual \
  --isa-module RISCV64 Proofs.P256PointLoad.RISCVEqual \
  --isa-module X86_64 Proofs.P256PointLoad.X86Equal > "$output/p256-point-load-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.P256PointLoad.ARMFPCR \
  Crypto.P256.PointLoad.ARM64.FramedSchedule.preservesFPCR > "$output/p256-point-load-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_p256_point_load_linked_images.py > "$output/p256-point-load-artifacts.json"
python3 -I tests/runner/test_p256_point_load_linked_images.py > "$output/p256-point-load-mutations.log"
lake env lean --run tests/runner/lean/GenerateP256PointLoad.lean > "$output/p256-point-load-inputs.txt"
tests/runner/check_p256_point_load_native.sh
python3 -I tests/runner/hmac_equal.py report --p256-point-load
