#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-hash-to-g2-point-status.json" "$output/checked-equal-bls-hash-to-g2-point.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-hash-to-g2-point-dependencies.json"
python3 -I tests/runner/check_bls_hash_to_g2_point_linked_images.py --build "$build" > "$output/bls-hash-to-g2-point-artifacts.json"
lake build +Proofs.BlsHashToG2PointEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsHashToG2PointVectors.lean > "$output/bls-hash-to-g2-point-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsHashToG2PointStandard.lean > "$output/bls-hash-to-g2-point-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsHashToG2Point.lean > "$output/bls-hash-to-g2-point-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsHashToG2PointEqual "$output/bls-hash-to-g2-point-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsHashToG2Point.ARMEqual \
    --isa-module X86_64 Proofs.BlsHashToG2Point.X86Equal \
    --isa-module RISCV64 Proofs.BlsHashToG2Point.RISCVEqual > "$output/bls-hash-to-g2-point-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsHashToG2Point.ARMAmbient \
        Crypto.BlsHashToG2Point.ARM64.Stages.Serial.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-hash-to-g2-point-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_hash_to_g2_point_linked_images.py --build "$build" > "$output/bls-hash-to-g2-point-mutations.log"
tests/runner/check_bls_hash_to_g2_point_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-hash-to-g2-point --build "$build" --evidence "$output"
