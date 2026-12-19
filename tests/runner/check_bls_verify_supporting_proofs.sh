#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-verify-status.json" "$output/checked-equal-bls-verify.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-verify-dependencies.json"
python3 -I tests/runner/check_bls_verify_linked_images.py --build "$build" > "$output/bls-verify-artifacts.json"
lake build +Proofs.BlsVerifyEqual:olean +Proofs.BlsVerify.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsVerifyVectors.lean > "$output/bls-verify-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsVerifyStandard.lean > "$output/bls-verify-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsVerify.lean > "$output/bls-verify-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsVerifyEqual "$output/bls-verify-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsVerify.ARMEqual \
    --isa-module X86_64 Proofs.BlsVerify.X86Equal \
    --isa-module RISCV64 Proofs.BlsVerify.RISCVEqual > "$output/bls-verify-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsVerify.ARMInvocation \
        Crypto.BlsVerify.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-verify-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_verify_linked_images.py --build "$build" > "$output/bls-verify-mutations.log"
tests/runner/check_bls_verify_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-verify --build "$build" --evidence "$output"
