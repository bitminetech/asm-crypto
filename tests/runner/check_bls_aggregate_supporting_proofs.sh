#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-aggregate-status.json" "$output/checked-equal-bls-aggregate.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-aggregate-dependencies.json"
python3 -I tests/runner/check_bls_aggregate_linked_images.py --build "$build" > "$output/bls-aggregate-artifacts.json"
lake build +Proofs.BlsAggregateEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsAggregateVectors.lean > "$output/bls-aggregate-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsAggregateStandard.lean > "$output/bls-aggregate-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsAggregate.lean > "$output/bls-aggregate-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsAggregateEqual "$output/bls-aggregate-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsAggregate.ARMEqual \
    --isa-module X86_64 Proofs.BlsAggregate.X86Equal \
    --isa-module RISCV64 Proofs.BlsAggregate.RISCVEqual > "$output/bls-aggregate-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsAggregate.ARMFPCR \
        Crypto.BlsAggregate.ARM64.referenceWithFPCR
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsAggregate.ARMFPCR \
        Crypto.BlsAggregate.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-aggregate-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_aggregate_linked_images.py --build "$build" > "$output/bls-aggregate-mutations.log"
tests/runner/check_bls_aggregate_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-aggregate --build "$build" --evidence "$output"
