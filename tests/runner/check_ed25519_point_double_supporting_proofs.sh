#!/bin/sh
# Check the Ed25519 point doubler claim against all thirteen linked target profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/ed25519-point-double-status.json" "$output/checked-equal-ed25519-point-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/ed25519-point-double-dependencies.json"
lake build +Proofs.Ed25519PointDouble.AllEqual:olean +Proofs.SailClaimAudit:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated \
  --image ed25519-point-double --check > "$output/ed25519-point-double-sail.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedEd25519PointDouble.lean > "$output/ed25519-point-double-expected.log"
lake env lean tests/runner/lean/CheckEd25519PointDoubleEqual.lean > "$output/ed25519-point-double-axioms.log"
python3 -I tests/runner/check_ed25519_point_double_linked_images.py > "$output/ed25519-point-double-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PointDouble.AllEqual "$output/ed25519-point-double-axioms.log" \
  --isa-module ARM64 Proofs.Ed25519PointDouble.ARM64Equal \
  --isa-module X86_64 Proofs.Ed25519PointDouble.X86Equal \
  --isa-module RISCV64 Proofs.Ed25519PointDouble.RISCV64Equal > "$output/ed25519-point-double-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --ed25519-point-double
