#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-coset-fft-status.json" "$output/checked-equal-kzg-coset-fft.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-coset-fft-dependencies.json"
lake build +Proofs.KzgCosetFftEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgCosetFft.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgCosetFft.lean > "$output/kzg-coset-fft-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgCosetFftVectors.lean > "$output/kzg-coset-fft-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgCosetFft.lean > "$output/kzg-coset-fft-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgCosetFftEqual "$output/kzg-coset-fft-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgCosetFft.ARMEqual \
  --isa-module RISCV64 Proofs.KzgCosetFft.RISCVEqual \
  --isa-module X86_64 Proofs.KzgCosetFft.X86Equal > "$output/kzg-coset-fft-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgCosetFft.ARMFPCR \
  Crypto.Kzg.CosetFft.ARM64.execution_framed > "$output/kzg-coset-fft-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_coset_fft_linked_images.py > "$output/kzg-coset-fft-artifacts.json"
python3 -I tests/runner/test_kzg_coset_fft_linked_mutations.py > "$output/kzg-coset-fft-mutations.log"
tests/runner/check_kzg_coset_fft_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-coset-fft
