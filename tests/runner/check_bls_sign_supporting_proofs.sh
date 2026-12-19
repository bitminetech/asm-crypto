#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-sign-status.json" "$output/checked-equal-bls-sign.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-sign-dependencies.json"
python3 -I tests/runner/check_bls_sign_linked_images.py --build "$build" > "$output/bls-sign-artifacts.json"
lake build +Proofs.BlsSignEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsSignVectors.lean > "$output/bls-sign-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsSignStandard.lean > "$output/bls-sign-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsSign.lean > "$output/bls-sign-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsSignEqual "$output/bls-sign-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsSign.ARMEqual \
    --isa-module X86_64 Proofs.BlsSign.X86Equal \
    --isa-module RISCV64 Proofs.BlsSign.RISCVEqual > "$output/bls-sign-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsSign.ARMAmbient \
        Crypto.BlsSign.ARM64.Stages.Serial.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-sign-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_sign_linked_images.py --build "$build" > "$output/bls-sign-mutations.log"
tests/runner/check_bls_sign_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-sign --build "$build" --evidence "$output"
