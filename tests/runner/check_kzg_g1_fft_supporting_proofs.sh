#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-g1-fft-status.json" "$output/checked-equal-kzg-g1-fft.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-g1-fft-dependencies.json"
lake build +Proofs.KzgG1FftEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgG1Fft.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgG1Fft.lean > "$output/kzg-g1-fft-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgG1FftVectors.lean > "$output/kzg-g1-fft-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgG1Fft.lean > "$output/kzg-g1-fft-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgG1FftEqual "$output/kzg-g1-fft-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgG1Fft.ARMEqual \
  --isa-module RISCV64 Proofs.KzgG1Fft.RISCVEqual \
  --isa-module X86_64 Proofs.KzgG1Fft.X86Equal > "$output/kzg-g1-fft-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgG1Fft.ARMFPCR \
  Crypto.Kzg.G1Fft.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.G1Fft.ARM64.referenceWithFPCR Crypto.Kzg.G1Fft.ARM64.pairedWithFPCR > "$output/kzg-g1-fft-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_g1_fft_linked_images.py > "$output/kzg-g1-fft-artifacts.json"
python3 -I tests/runner/test_kzg_g1_fft_linked_mutations.py > "$output/kzg-g1-fft-mutations.log"
tests/runner/check_kzg_g1_fft_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-g1-fft
