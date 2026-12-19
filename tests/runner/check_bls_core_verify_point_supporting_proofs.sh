#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-core-verify-point-status.json" "$output/checked-equal-bls-core-verify-point.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-core-verify-point-dependencies.json"
python3 -I tests/runner/check_bls_core_verify_point_linked_images.py --build "$build" > "$output/bls-core-verify-point-artifacts.json"
lake build +Proofs.BlsCoreVerifyPointEqual:olean +Proofs.BlsCoreVerifyPoint.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsCoreVerifyPointVectors.lean > "$output/bls-core-verify-point-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsCoreVerifyPointStandard.lean > "$output/bls-core-verify-point-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsCoreVerifyPoint.lean > "$output/bls-core-verify-point-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsCoreVerifyPointEqual "$output/bls-core-verify-point-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsCoreVerifyPoint.ARMEqual \
    --isa-module X86_64 Proofs.BlsCoreVerifyPoint.X86Equal \
    --isa-module RISCV64 Proofs.BlsCoreVerifyPoint.RISCVEqual > "$output/bls-core-verify-point-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsCoreVerifyPoint.ARMInvocation \
        Crypto.BlsCoreVerifyPoint.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsXmd.ARMSchedule \
        Crypto.BlsXmd.ARM64.Schedule.preservesFPCR
} > "$output/bls-core-verify-point-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_core_verify_point_linked_images.py --build "$build" > "$output/bls-core-verify-point-mutations.log"
tests/runner/check_bls_core_verify_point_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-core-verify-point --build "$build" --evidence "$output"
