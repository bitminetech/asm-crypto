#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-pairing-check-status.json" "$output/checked-equal-bls-pairing-check.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-pairing-check-dependencies.json"
python3 -I tests/runner/check_bls_pairing_check_linked_images.py --build "$build" > "$output/bls-pairing-check-artifacts.json"
lake build +Proofs.BlsPairingCheckEqual:olean +Proofs.BlsPairingCheck.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsPairingCheckVectors.lean > "$output/bls-pairing-check-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsPairingCheckStandard.lean > "$output/bls-pairing-check-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsPairingCheck.lean > "$output/bls-pairing-check-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsPairingCheckEqual "$output/bls-pairing-check-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsPairingCheck.ARMEqual \
    --isa-module X86_64 Proofs.BlsPairingCheck.X86Equal \
    --isa-module RISCV64 Proofs.BlsPairingCheck.RISCVEqual > "$output/bls-pairing-check-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsPairingCheck.ARMInvocation \
        Crypto.BlsPairingCheck.ARM64.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-pairing-check-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_pairing_check_linked_images.py --build "$build" > "$output/bls-pairing-check-mutations.log"
tests/runner/check_bls_pairing_check_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-pairing-check --build "$build" --evidence "$output"
