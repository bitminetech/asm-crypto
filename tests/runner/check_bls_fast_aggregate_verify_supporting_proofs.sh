#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-fast-aggregate-verify-status.json" "$output/checked-equal-bls-fast-aggregate-verify.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fast-aggregate-verify-dependencies.json"
python3 -I tests/runner/check_bls_fast_aggregate_verify_linked_images.py --build "$build" > "$output/bls-fast-aggregate-verify-artifacts.json"
lake build +Proofs.BlsFastAggregateVerifyEqual:olean +Proofs.BlsFastAggregateVerify.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsFastAggregateVerifyVectors.lean > "$output/bls-fast-aggregate-verify-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsFastAggregateVerifyStandard.lean > "$output/bls-fast-aggregate-verify-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsFastAggregateVerify.lean > "$output/bls-fast-aggregate-verify-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFastAggregateVerifyEqual "$output/bls-fast-aggregate-verify-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsFastAggregateVerify.ARMEqual \
    --isa-module X86_64 Proofs.BlsFastAggregateVerify.X86Equal \
    --isa-module RISCV64 Proofs.BlsFastAggregateVerify.RISCVEqual > "$output/bls-fast-aggregate-verify-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFastAggregateVerify.ARMInvocation \
        Crypto.BlsFastAggregateVerify.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-fast-aggregate-verify-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_fast_aggregate_verify_linked_images.py --build "$build" > "$output/bls-fast-aggregate-verify-mutations.log"
tests/runner/check_bls_fast_aggregate_verify_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fast-aggregate-verify --build "$build" --evidence "$output"
