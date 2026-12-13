#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS and KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-validate-g1-status.json" "$output/checked-equal-kzg-validate-g1.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-validate-g1-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-validate-g1 --output lean --module-prefix Proofs.RISCV64.Generated --check > "$output/kzg-validate-g1-sail-image.log"
lake build +Proofs.KzgValidateG1Equal:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgValidateG1.lean > "$output/kzg-validate-g1-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckKzgValidateG1.lean > "$output/kzg-validate-g1-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgValidateG1Equal "$output/kzg-validate-g1-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgValidateG1.ARMEqual \
  --isa-module RISCV64 Proofs.KzgValidateG1.RISCVEqual \
  --isa-module X86_64 Proofs.KzgValidateG1.X86Equal > "$output/kzg-validate-g1-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgValidateG1.ARMFPCR \
  Crypto.BlsKeyValidate.ARM64.FramedSchedule.preservesFPCR \
  Crypto.KzgValidateG1.ARM64.referenceWithFPCR \
  Crypto.KzgValidateG1.ARM64.pairedWithFPCR > "$output/kzg-validate-g1-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_kzg_validate_g1_native.py --reference-vectors > "$output/kzg-validate-g1-reference-vectors.txt"
lake env lean --tstack=400000 --run tests/runner/lean/KzgValidateG1Vectors.lean   "$output/kzg-validate-g1-reference-vectors.txt" > "$output/kzg-validate-g1-reference-vectors.log"
python3 -I tests/runner/test_kzg_validate_g1_linked_mutations.py > "$output/kzg-validate-g1-mutations.log"
python3 -I tests/runner/test_kzg_validate_g1_native.py > "$output/kzg-validate-g1-direct.log"
vectors=${KZG_VECTORS:-vectors}
{
  for isa in x86_64 arm64 riscv64; do
    for profile in "" -sha; do
      if [ "$isa" = riscv64 ] && [ "$profile" = -sha ]; then
        continue
      fi
      echo "linux-$isa$profile"
      binary="build/linux-$isa/runner$profile"
      case $isa in
        x86_64) "$binary" "$vectors" bls-official.bin bls-generated.bin kzg-official.bin kzg-generated.bin ;;
        arm64) qemu-aarch64 "$binary" "$vectors" bls-official.bin bls-generated.bin kzg-official.bin kzg-generated.bin ;;
        riscv64) qemu-riscv64 "$binary" "$vectors" bls-official.bin bls-generated.bin kzg-official.bin kzg-generated.bin ;;
      esac
    done
  done
} > "$output/kzg-validate-g1-production.log"
python3 -I tests/runner/hmac_equal.py report --kzg-validate-g1
