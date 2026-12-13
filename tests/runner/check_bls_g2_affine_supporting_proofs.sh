#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-affine-status.json" "$output/checked-equal-bls-g2-affine.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-affine-dependencies.json"
lake build +Proofs.BlsG2AffineEqual:olean +Proofs.BlsG2Affine.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsG2AffineVectors.lean > "$output/bls-g2-affine-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG2AffineStandard.lean > "$output/bls-g2-affine-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG2Affine.lean > "$output/bls-g2-affine-axioms.log"
python3 -I tests/runner/check_bls_g2_affine_linked_images.py > "$output/bls-g2-affine-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2AffineEqual "$output/bls-g2-affine-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2Affine.ARMAmbient \
    --isa-module X86_64 Proofs.BlsG2Affine.X86Equal \
    --isa-module RISCV64 Proofs.BlsG2Affine.RISCVAmbient > "$output/bls-g2-affine-kernel.log" 2>&1
{
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Affine.ARMAmbient \
        Crypto.BlsG2Affine.ARM64.Ambient.scheduled_fpcr
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-affine-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_affine_linked_images.py > "$output/bls-g2-affine-mutations.log"
tests/runner/check_bls_g2_affine_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-affine
