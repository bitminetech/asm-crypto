#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-psi-status.json" "$output/checked-equal-bls-psi.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-psi-dependencies.json"
python3 -I tests/runner/check_bls_psi_linked_images.py --build "$build" > "$output/bls-psi-artifacts.json"
lake build +Proofs.BlsPsiEqual:olean +Proofs.BlsPsi.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsPsiVectors.lean > "$output/bls-psi-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsPsiStandard.lean > "$output/bls-psi-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsPsi.lean > "$output/bls-psi-axioms.log"
{
    for entry in ARM64:ARMEqual X86_64:X86Equal X86_64.ADX:X86ADXEqual RISCV64:RISCVEqual; do
        isa=${entry%:*}
        module=${entry#*:}
        lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean \
            "Proofs.BlsPsi.$module" "Crypto.BlsPsi.$isa.bls_psi.equal"
    done
} > "$output/bls-psi-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsPsi.ARMEqual \
        Crypto.BlsPsi.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-psi-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_psi_linked_images.py --build "$build" > "$output/bls-psi-mutations.log"
tests/runner/check_bls_psi_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-psi --build "$build" --evidence "$output"
