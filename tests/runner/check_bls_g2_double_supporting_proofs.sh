#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-double-status.json" "$output/checked-equal-bls-g2-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-double-dependencies.json"
python3 -I tests/runner/check_bls_g2_double_linked_images.py --build "$build" > "$output/bls-g2-double-artifacts.json"
lake build +Proofs.BlsG2DoubleEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsG2DoubleVectors.lean > "$output/bls-g2-double-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsG2DoubleStandard.lean > "$output/bls-g2-double-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsG2Double.lean > "$output/bls-g2-double-axioms.log"
{
    for entry in ARM64:ARMEqual X86_64:X86Equal X86_64.ADX:X86Equal RISCV64:RISCVEqual; do
        isa=${entry%:*}
        module=${entry#*:}
        lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean \
            "Proofs.BlsG2Double.$module" "Crypto.BlsG2Double.$isa.bls_g2_double.equal"
    done
} > "$output/bls-g2-double-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Double.ARMEqual \
        Crypto.BlsG2Double.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-double-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_double_linked_images.py --build "$build" > "$output/bls-g2-double-mutations.log"
tests/runner/check_bls_g2_double_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-double --build "$build" --evidence "$output"
