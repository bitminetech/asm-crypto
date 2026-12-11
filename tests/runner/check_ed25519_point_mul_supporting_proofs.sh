#!/bin/sh
# Check the Ed25519 point multiplication claim against all thirteen linked target profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-point-mul-status.json" "$output/checked-equal-ed25519-point-mul.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-point-mul-dependencies.json"
lake build +Proofs.Ed25519PointMul.AllEqual:olean +Proofs.SailClaimAudit:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated \
  --image ed25519-point-mul --check > "$output/ed25519-point-mul-sail.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedEd25519PointMul.lean > "$output/ed25519-point-mul-expected.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519PointMulEqual.lean > "$output/ed25519-point-mul-axioms.log"
python3 -I tests/runner/check_ed25519_point_mul_linked_images.py > "$output/ed25519-point-mul-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PointMul.AllEqual "$output/ed25519-point-mul-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.Ed25519PointMul.ARM64Equal \
  --isa-module X86_64 Proofs.Ed25519PointMul.X86Equal \
  --isa-module RISCV64 Proofs.Ed25519PointMul.RISCV64Equal > "$output/ed25519-point-mul-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-point-mul
