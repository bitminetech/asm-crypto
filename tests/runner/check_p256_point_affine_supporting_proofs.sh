#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/p256-point-affine-status.json" "$output/checked-equal-p256-point-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/p256-point-affine-dependencies.json"
ulimit -s 524288
lake build +Proofs.P256PointAffineEqual:olean +Proofs.SailClaimAudit:olean +Reference.P256PointAffineEthLib:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/P256PointAffineVectors.lean > "$output/p256-point-affine-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointAffineEthLib.lean > "$output/p256-point-affine-ethlib-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckP256PointAffine.lean > "$output/p256-point-affine-axioms.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedP256PointAffine.lean
lake env leanchecker --fresh Proofs.P256PointAffineEqual
prefix="$output/p256-point-affine"
lake env lean --tstack=400000 --run tests/runner/lean/GenerateP256PointAffine.lean > "$prefix-inputs.txt"
python3 -I tests/runner/check_p256_point_affine_vectors.py > "$prefix-direct.log"
python3 -I tests/runner/test_p256_point_affine_callers.py > "$prefix-mutations.log"
python3 -I tests/runner/check_p256_projective_trace.py --operation affine > "$prefix-trace.log"
python3 -I tests/runner/check_p256_point_affine_linked_images.py --all-profiles > "$output/p256-point-affine-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.P256PointAffineEqual "$output/p256-point-affine-axioms.log" \
  --isa-module ARM64 Proofs.P256PointAffine.ARMFPCR \
  --lean-thread-stack-kb 400000 \
  --isa-module RISCV64 Proofs.P256PointAffine.RISCVEqual --isa-module X86_64 Proofs.P256PointAffine.X86Equal > "$output/p256-point-affine-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Reference.P256PointAffineEthLib Crypto.P256.PointAffine.reference_eq_ethlibPair Crypto.P256.PointAffine.ethlibPoint_infinity Crypto.P256.PointAffine.reference_infinity Crypto.P256.PointAffine.ethlibPoint_affine > "$output/p256-point-affine-ethlib-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --p256-point-affine
