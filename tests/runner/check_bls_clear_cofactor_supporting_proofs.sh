#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-clear-cofactor-status.json" "$output/checked-equal-bls-clear-cofactor.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-clear-cofactor-dependencies.json"
python3 -I tests/runner/check_bls_clear_cofactor_linked_images.py --build "$build" > "$output/bls-clear-cofactor-artifacts.json"
python3 -I tests/runner/generate_bls_clear_cofactor_sail.py --check
lake build +Proofs.BlsClearCofactorEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsClearCofactorVectors.lean > "$output/bls-clear-cofactor-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsClearCofactorStandard.lean > "$output/bls-clear-cofactor-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsClearCofactor.lean > "$output/bls-clear-cofactor-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsClearCofactorEqual "$output/bls-clear-cofactor-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsClearCofactor.ARMEqual \
    --isa-module X86_64 Proofs.BlsClearCofactor.X86Equal \
    --isa-module RISCV64 Proofs.BlsClearCofactor.RISCVEqual > "$output/bls-clear-cofactor-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsClearCofactor.ARMEqual \
        Crypto.BlsClearCofactor.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-clear-cofactor-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_clear_cofactor_linked_images.py --build "$build" > "$output/bls-clear-cofactor-mutations.log"
tests/runner/check_bls_clear_cofactor_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-clear-cofactor --build "$build" --evidence "$output"
