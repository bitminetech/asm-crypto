#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-xmd-status.json" "$output/checked-equal-bls-xmd.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-xmd-dependencies.json"
python3 -I tests/runner/check_bls_xmd_linked_images.py --build "$build" > "$output/bls-xmd-artifacts.json"
lake build +Proofs.BlsXmdEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsXmdVectors.lean > "$output/bls-xmd-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsXmdStandard.lean > "$output/bls-xmd-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsXmd.lean > "$output/bls-xmd-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsXmdEqual "$output/bls-xmd-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsXmd.ARMEqual \
    --isa-module X86_64 Proofs.BlsXmd.X86Equal \
    --isa-module RISCV64 Proofs.BlsXmd.RISCVEqual > "$output/bls-xmd-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Path.scheduled
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-xmd-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_xmd_linked_images.py --build "$build" > "$output/bls-xmd-mutations.log"
tests/runner/check_bls_xmd_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-xmd --build "$build" --evidence "$output"
