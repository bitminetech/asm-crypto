#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fft-status.json" "$output/checked-equal-kzg-fft.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fft-dependencies.json"
lake build +Proofs.KzgFftEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgFft.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgFft.lean > "$output/kzg-fft-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgFftVectors.lean > "$output/kzg-fft-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgFft.lean > "$output/kzg-fft-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFftEqual "$output/kzg-fft-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgFft.ARMEqual \
  --isa-module RISCV64 Proofs.KzgFft.RISCVEqual \
  --isa-module X86_64 Proofs.KzgFft.X86Equal > "$output/kzg-fft-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgFft.ARMFPCR \
  Crypto.Kzg.Fft.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.Fft.ARM64.referenceWithFPCR Crypto.Kzg.Fft.ARM64.pairedWithFPCR > "$output/kzg-fft-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_fft_linked_images.py > "$output/kzg-fft-artifacts.json"
python3 -I tests/runner/test_kzg_fft_linked_mutations.py > "$output/kzg-fft-mutations.log"
tests/runner/check_kzg_fft_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-fft
