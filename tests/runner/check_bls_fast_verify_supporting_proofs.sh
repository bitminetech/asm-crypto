#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-fast-verify-status.json" "$output/checked-equal-bls-fast-verify.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fast-verify-dependencies.json"
python3 -I tests/runner/check_bls_fast_verify_linked_images.py --build "$build" > "$output/bls-fast-verify-artifacts.json"
lake build +Proofs.BlsFastVerifyEqual:olean +Proofs.BlsFastVerify.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsFastVerifyVectors.lean > "$output/bls-fast-verify-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsFastVerifyStandard.lean > "$output/bls-fast-verify-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsFastVerify.lean > "$output/bls-fast-verify-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFastVerifyEqual "$output/bls-fast-verify-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsFastVerify.ARMEqual \
    --isa-module X86_64 Proofs.BlsFastVerify.X86Equal \
    --isa-module RISCV64 Proofs.BlsFastVerify.RISCVEqual > "$output/bls-fast-verify-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFastVerify.ARMInvocation \
        Crypto.BlsFastVerify.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-fast-verify-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_fast_verify_linked_images.py --build "$build" > "$output/bls-fast-verify-mutations.log"
tests/runner/check_bls_fast_verify_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fast-verify --build "$build" --evidence "$output"
