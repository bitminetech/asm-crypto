#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-core-verify-status.json" "$output/checked-equal-bls-core-verify.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-core-verify-dependencies.json"
python3 -I tests/runner/check_bls_core_verify_linked_images.py --build "$build" > "$output/bls-core-verify-artifacts.json"
lake build +Proofs.BlsCoreVerifyEqual:olean +Proofs.BlsCoreVerify.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsCoreVerifyVectors.lean > "$output/bls-core-verify-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsCoreVerifyStandard.lean > "$output/bls-core-verify-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsCoreVerify.lean > "$output/bls-core-verify-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsCoreVerifyEqual "$output/bls-core-verify-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsCoreVerify.ARMEqual \
    --isa-module X86_64 Proofs.BlsCoreVerify.X86Equal \
    --isa-module RISCV64 Proofs.BlsCoreVerify.RISCVEqual > "$output/bls-core-verify-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsCoreVerify.ARMInvocation \
        Crypto.BlsCoreVerify.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-core-verify-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_core_verify_linked_images.py --build "$build" > "$output/bls-core-verify-mutations.log"
tests/runner/check_bls_core_verify_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-core-verify --build "$build" --evidence "$output"
