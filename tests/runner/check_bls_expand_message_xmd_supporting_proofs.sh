#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-expand-message-xmd-status.json" "$output/checked-equal-bls-expand-message-xmd.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-expand-message-xmd-dependencies.json"
python3 -I tests/runner/check_bls_xmd_linked_images.py --build "$build" > "$output/bls-expand-message-xmd-artifacts.json"
lake build +Proofs.BlsExpandMessageXmdEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsExpandMessageXmdVectors.lean > "$output/bls-expand-message-xmd-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsExpandMessageXmdStandard.lean > "$output/bls-expand-message-xmd-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsExpandMessageXmd.lean > "$output/bls-expand-message-xmd-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsExpandMessageXmdEqual "$output/bls-expand-message-xmd-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsExpandMessageXmd.ARMEqual \
    --isa-module X86_64 Proofs.BlsExpandMessageXmd.X86Equal \
    --isa-module RISCV64 Proofs.BlsExpandMessageXmd.RISCVEqual > "$output/bls-expand-message-xmd-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Path.scheduled
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-expand-message-xmd-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_xmd_linked_images.py --build "$build" > "$output/bls-expand-message-xmd-mutations.log"
tests/runner/check_bls_expand_message_xmd_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-expand-message-xmd --build "$build" --evidence "$output"
