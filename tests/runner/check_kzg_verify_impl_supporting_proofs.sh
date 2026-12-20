#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/kzg-verify-impl-status.json" "$output/checked-equal-kzg-verify-impl.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-verify-impl-dependencies.json"
python3 -I tests/runner/check_kzg_verify_impl_linked_images.py --build "$build" > "$output/kzg-verify-impl-artifacts.json"
lake build +Proofs.KzgVerifyImplEqual:olean +Proofs.KzgVerifyImpl.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/KzgVerifyImplVectors.lean > "$output/kzg-verify-impl-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgVerifyImplStandard.lean > "$output/kzg-verify-impl-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckKzgVerifyImpl.lean > "$output/kzg-verify-impl-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgVerifyImplEqual "$output/kzg-verify-impl-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.KzgVerifyImpl.ARMEqual \
    --isa-module X86_64 Proofs.KzgVerifyImpl.X86Equal \
    --isa-module RISCV64 Proofs.KzgVerifyImpl.RISCVEqual > "$output/kzg-verify-impl-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgVerifyImpl.ARMInvocation \
        Crypto.Kzg.VerifyImpl.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/kzg-verify-impl-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_kzg_verify_impl_linked_images.py --build "$build" > "$output/kzg-verify-impl-mutations.log"
tests/runner/check_kzg_verify_impl_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-verify-impl --build "$build" --evidence "$output"
