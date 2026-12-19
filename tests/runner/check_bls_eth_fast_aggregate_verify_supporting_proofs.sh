#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-eth-fast-aggregate-verify-status.json" "$output/checked-equal-bls-eth-fast-aggregate-verify.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-eth-fast-aggregate-verify-dependencies.json"
python3 -I tests/runner/check_bls_eth_fast_aggregate_verify_linked_images.py --build "$build" > "$output/bls-eth-fast-aggregate-verify-artifacts.json"
lake build +Proofs.BlsEthFastAggregateVerifyEqual:olean +Proofs.BlsEthFastAggregateVerify.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsEthFastAggregateVerifyVectors.lean > "$output/bls-eth-fast-aggregate-verify-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsEthFastAggregateVerifyStandard.lean > "$output/bls-eth-fast-aggregate-verify-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsEthFastAggregateVerify.lean > "$output/bls-eth-fast-aggregate-verify-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsEthFastAggregateVerifyEqual "$output/bls-eth-fast-aggregate-verify-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsEthFastAggregateVerify.ARMEqual \
    --isa-module X86_64 Proofs.BlsEthFastAggregateVerify.X86Equal \
    --isa-module RISCV64 Proofs.BlsEthFastAggregateVerify.RISCVEqual > "$output/bls-eth-fast-aggregate-verify-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsEthFastAggregateVerify.ARMInvocation \
        Crypto.BlsEthFastAggregateVerify.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-eth-fast-aggregate-verify-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_eth_fast_aggregate_verify_linked_images.py --build "$build" > "$output/bls-eth-fast-aggregate-verify-mutations.log"
tests/runner/check_bls_eth_fast_aggregate_verify_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-eth-fast-aggregate-verify --build "$build" --evidence "$output"
