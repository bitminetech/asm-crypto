#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g1-affine-status.json" "$output/checked-equal-bls-g1-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-affine-dependencies.json"
lake build +Proofs.BlsG1AffineEqual:olean +Proofs.BlsG1Affine.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG1AffineVectors.lean > "$output/bls-g1-affine-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG1AffineStandard.lean > "$output/bls-g1-affine-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1Affine.lean > "$output/bls-g1-affine-axioms.log"
python3 -I tests/runner/check_bls_g1_affine_linked_images.py > "$output/bls-g1-affine-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1AffineEqual "$output/bls-g1-affine-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG1Affine.ARMAmbient \
    --isa-module X86_64 Proofs.BlsG1Affine.X86Equal \
    --isa-module RISCV64 Proofs.BlsG1Affine.RISCVAmbient > "$output/bls-g1-affine-kernel.log" 2>&1
{
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG1Affine.ARMAmbient \
        Crypto.BlsG1Affine.ARM64.Ambient.scheduled_fpcr
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g1-affine-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g1_affine_linked_images.py > "$output/bls-g1-affine-mutations.log"
tests/runner/check_bls_g1_affine_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g1-affine
