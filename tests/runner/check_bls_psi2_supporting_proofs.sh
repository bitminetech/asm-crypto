#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-psi2-status.json" "$output/checked-equal-bls-psi2.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-psi2-dependencies.json"
lake build +Proofs.BlsPsi2Equal:olean +Proofs.BlsPsi2.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsPsi2Vectors.lean > "$output/bls-psi2-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsPsi2Standard.lean > "$output/bls-psi2-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsPsi2.lean > "$output/bls-psi2-axioms.log"
python3 -I tests/runner/check_bls_psi2_linked_images.py --build "$build" > "$output/bls-psi2-artifacts.json"
{
    for entry in ARM64:ARMEqual X86_64:X86Equal X86_64.ADX:X86ADXEqual RISCV64:RISCVEqual; do
        isa=${entry%:*}
        module=${entry#*:}
        lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean \
            "Proofs.BlsPsi2.$module" "Crypto.BlsPsi2.$isa.bls_psi2.equal"
    done
} > "$output/bls-psi2-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsPsi2.ARMEqual \
        Crypto.BlsPsi2.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-psi2-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_psi2_linked_images.py --build "$build" > "$output/bls-psi2-mutations.log"
tests/runner/check_bls_psi2_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-psi2 --build "$build" --evidence "$output"
