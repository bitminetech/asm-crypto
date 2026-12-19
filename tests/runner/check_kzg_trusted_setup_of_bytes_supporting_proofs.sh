#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen artifact profiles.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
export ASM_CRYPTO_BUILD="$build" ASM_CRYPTO_VERIFICATION_OUTPUT="$output"
mkdir -p "$output"
ulimit -s 524288
rm -f "$output/kzg-trusted-setup-of-bytes-status.json" "$output/checked-equal-kzg-trusted-setup-of-bytes.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-trusted-setup-of-bytes-dependencies.json"
python3 -I tests/runner/check_kzg_trusted_setup_of_bytes_linked_images.py --build "$build" > "$output/kzg-trusted-setup-of-bytes-artifacts.json"
lake build +Proofs.KzgTrustedSetupOfBytesEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/KzgTrustedSetupOfBytesVectors.lean > "$output/kzg-trusted-setup-of-bytes-vectors.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedKzgTrustedSetupOfBytesStandard.lean > "$output/kzg-trusted-setup-of-bytes-statement.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/CheckKzgTrustedSetupOfBytes.lean > "$output/kzg-trusted-setup-of-bytes-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgTrustedSetupOfBytesEqual "$output/kzg-trusted-setup-of-bytes-axioms.log" \
    --lean-thread-stack-kb 400000 \
    --isa-module ARM64 Proofs.KzgTrustedSetupOfBytes.ARMEqual \
    --isa-module X86_64 Proofs.KzgTrustedSetupOfBytes.X86Equal \
    --isa-module RISCV64 Proofs.KzgTrustedSetupOfBytes.RISCVEqual > "$output/kzg-trusted-setup-of-bytes-kernel.log" 2>&1
{
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgTrustedSetupOfBytes.ARMInvocation \
        Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.Call.realize
    lake env lean --trust=0 --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFrPow.ARMFPCR \
        Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR
} > "$output/kzg-trusted-setup-of-bytes-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_kzg_trusted_setup_of_bytes_linked_images.py --build "$build" > "$output/kzg-trusted-setup-of-bytes-mutations.log"
tests/runner/check_kzg_trusted_setup_of_bytes_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-trusted-setup-of-bytes --build "$build" --evidence "$output"
