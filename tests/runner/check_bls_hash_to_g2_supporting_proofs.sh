#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-hash-to-g2-status.json" "$output/checked-equal-bls-hash-to-g2.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-hash-to-g2-dependencies.json"
python3 -I tests/runner/check_bls_hash_to_g2_linked_images.py --build "$build" > "$output/bls-hash-to-g2-artifacts.json"
lake build +Proofs.BlsHashToG2Equal:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsHashToG2Vectors.lean > "$output/bls-hash-to-g2-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsHashToG2Standard.lean > "$output/bls-hash-to-g2-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsHashToG2.lean > "$output/bls-hash-to-g2-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsHashToG2Equal "$output/bls-hash-to-g2-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsHashToG2.ARMEqual \
    --isa-module X86_64 Proofs.BlsHashToG2.X86Equal \
    --isa-module RISCV64 Proofs.BlsHashToG2.RISCVEqual > "$output/bls-hash-to-g2-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsHashToG2.ARMAmbient \
        Crypto.BlsHashToG2.ARM64.Stages.Serial.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-hash-to-g2-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_hash_to_g2_linked_images.py --build "$build" > "$output/bls-hash-to-g2-mutations.log"
tests/runner/check_bls_hash_to_g2_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-hash-to-g2 --build "$build" --evidence "$output"
