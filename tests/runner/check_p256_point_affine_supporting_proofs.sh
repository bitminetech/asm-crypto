#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-affine-status.json" "$output/checked-equal-p256-point-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-affine-dependencies.json"
lake build +Proofs.P256PointAffineEqual:olean +Proofs.SailClaimAudit:olean +Reference.P256PointAffineEthLib:olean
lake env lean --tstack=400000 tests/runner/lean/P256PointAffineVectors.lean > "$output/p256-point-affine-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointAffineEthLib.lean > "$output/p256-point-affine-ethlib-axioms.log"
lake env lean --tstack=400000 tests/runner/lean/CheckP256PointAffine.lean > "$output/p256-point-affine-axioms.log"
python3 -I tests/runner/check_p256_point_affine_linked_images.py > "$output/p256-point-affine-artifacts.json"
# The x86 power-call proof requires more kernel stack during empty-environment replay.
ulimit -s 1048576
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointAffineEqual "$output/p256-point-affine-axioms.log" \
  --lean-thread-stack-kb 800000 \
  --isa-module ARM64 Proofs.P256PointAffine.ARMEqual \
  --isa-module X86_64 Proofs.P256PointAffine.X86Equal \
  --isa-module RISCV64 Proofs.P256PointAffine.RISCVEqual > "$output/p256-point-affine-kernel.log" 2>&1
lake env lean --tstack=800000 --run tests/runner/lean/ReplayEqual.lean Reference.P256PointAffineEthLib   Crypto.P256.PointAffine.reference_eq_ethlibPair   Crypto.P256.PointAffine.ethlibPoint_infinity   Crypto.P256.PointAffine.ethlibPoint_affine   Crypto.P256.PointAffine.reference_infinity > "$output/p256-point-affine-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-affine
