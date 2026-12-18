#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/bls-miller-add-status.json" "$output/checked-equal-bls-miller-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-miller-add-dependencies.json"
python3 -I tests/runner/check_bls_miller_linked_images.py --step add --build "$build" > "$output/bls-miller-add-artifacts.json"
lake build +Proofs.BlsMillerAddEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/BlsMillerAddVectors.lean > "$output/bls-miller-add-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedBlsMillerAddStandard.lean > "$output/bls-miller-add-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckBlsMillerAdd.lean > "$output/bls-miller-add-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsMillerAddEqual "$output/bls-miller-add-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.BlsMillerAdd.ARMEqual \
    --isa-module X86_64 Proofs.BlsMillerAdd.X86Equal \
    --isa-module RISCV64 Proofs.BlsMillerAdd.RISCVEqual > "$output/bls-miller-add-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsMiller.ARMFPCR \
        Crypto.BlsMiller.ARM64.scheduledFPCR
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsMiller.ARMFPCR \
        Crypto.BlsMiller.ARM64.FramedSchedule.preservesFPCR
} > "$output/bls-miller-add-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_miller_linked_images.py --step add --build "$build" > "$output/bls-miller-add-mutations.log"
tests/runner/check_bls_miller_add_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-miller-add --build "$build" --evidence "$output"
