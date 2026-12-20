#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-fast-aggregate-verify-cached-status.json" "$output/checked-equal-bls-fast-aggregate-verify-cached.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fast-aggregate-verify-cached-dependencies.json"
python3 -I tests/runner/check_bls_fast_aggregate_verify_cached_linked_images.py --build "$build" > "$output/bls-fast-aggregate-verify-cached-artifacts.json"
lake build +Proofs.BlsFastAggregateVerifyCachedEqual:olean +Proofs.BlsFastAggregateVerifyCached.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsFastAggregateVerifyCachedVectors.lean > "$output/bls-fast-aggregate-verify-cached-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsFastAggregateVerifyCachedStandard.lean > "$output/bls-fast-aggregate-verify-cached-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsFastAggregateVerifyCached.lean > "$output/bls-fast-aggregate-verify-cached-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFastAggregateVerifyCachedEqual "$output/bls-fast-aggregate-verify-cached-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsFastAggregateVerifyCached.ARMEqual \
    --isa-module X86_64 Proofs.BlsFastAggregateVerifyCached.X86Equal \
    --isa-module RISCV64 Proofs.BlsFastAggregateVerifyCached.RISCVEqual > "$output/bls-fast-aggregate-verify-cached-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFastAggregateVerifyCached.ARMInvocation \
        Crypto.BlsFastAggregateVerifyCached.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-fast-aggregate-verify-cached-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_fast_aggregate_verify_cached_linked_images.py --build "$build" > "$output/bls-fast-aggregate-verify-cached-mutations.log"
tests/runner/check_bls_fast_aggregate_verify_cached_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fast-aggregate-verify-cached --build "$build" --evidence "$output"
