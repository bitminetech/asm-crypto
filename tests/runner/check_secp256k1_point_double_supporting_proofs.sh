#!/bin/sh
# Rebuild the statements for all ISAs and check the linked artifacts and Linux vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
prefix="$output/secp256k1-point-double"
rm -f "$prefix-status.json" "$output/checked-equal-secp256k1-point-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$prefix-dependencies.json"
lake build +Proofs.Secp256k1PointDouble:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1PointDouble.lean
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1PointDouble.lean > "$prefix-axioms.log"
module=Proofs.Secp256k1PointDouble
python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
  --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
  --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1
python3 -I tests/runner/check_secp256k1_projective_linked_images.py --op double > "$prefix-artifacts.json"
python3 -I tests/runner/test_secp256k1_point_double_callers.py > "$prefix-mutations.log"
sh tests/runner/check_secp256k1_point_double_native.sh
python3 -I tests/runner/hmac_equal.py report --secp256k1-point-double
