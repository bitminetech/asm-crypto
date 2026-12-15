#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-g2-add-status.json" "$output/checked-equal-bls-g2-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g2-add-dependencies.json"
python3 -I tests/runner/check_bls_g2_add_linked_images.py --build "$build" > "$output/bls-g2-add-artifacts.json"
lake build +Proofs.BlsG2AddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsG2AddVectors.lean > "$output/bls-g2-add-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsG2AddStandard.lean > "$output/bls-g2-add-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsG2Add.lean > "$output/bls-g2-add-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG2AddEqual "$output/bls-g2-add-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsG2Add.ARMEqual \
    --isa-module X86_64 Proofs.BlsG2Add.X86Equal \
    --isa-module RISCV64 Proofs.BlsG2Add.RISCVEqual > "$output/bls-g2-add-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG2Add.ARMEqual \
        Crypto.BlsG2Add.ARM64.scheduled_fpcr
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-g2-add-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_g2_add_linked_images.py --build "$build" > "$output/bls-g2-add-mutations.log"
tests/runner/check_bls_g2_add_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-g2-add --build "$build" --evidence "$output"
