#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-key-validate-status.json" "$output/checked-equal-bls-key-validate.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-key-validate-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-key-validate --output lean --module-prefix Proofs.RISCV64.Generated --check > "$output/bls-key-validate-sail-image.log"
lake build +Proofs.BlsKeyValidateEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsKeyValidate.lean > "$output/bls-key-validate-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsKeyValidate.lean > "$output/bls-key-validate-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsKeyValidateEqual "$output/bls-key-validate-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsKeyValidate.ARMEqual \
  --isa-module RISCV64 Proofs.BlsKeyValidate.RISCVEqual \
  --isa-module X86_64 Proofs.BlsKeyValidate.X86Equal > "$output/bls-key-validate-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsKeyValidate.ARMFPCR \
  Crypto.BlsKeyValidate.ARM64.FramedSchedule.preservesFPCR \
  Crypto.BlsKeyValidate.ARM64.referenceWithFPCR \
  Crypto.BlsKeyValidate.ARM64.pairedWithFPCR > "$output/bls-key-validate-fpcr-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsKeyValidate.RISCVSerial \
  Crypto.BlsKeyValidate.RISCV64.serial > "$output/bls-key-validate-serial-kernel.log" 2>&1
python3 -I tests/runner/test_bls_key_validate_linked_mutations.py > "$output/bls-key-validate-mutations.log"
python3 -I tests/runner/test_bls_key_validate_native.py > "$output/bls-key-validate-direct.log"
vectors=${BLS_VECTORS:-vectors}
{
  for isa in x86_64 arm64 riscv64; do
    for profile in "" -sha; do
      if [ "$isa" = riscv64 ] && [ "$profile" = -sha ]; then
        continue
      fi
      echo "linux-$isa$profile"
      binary="build/linux-$isa/runner$profile"
      case $isa in
        x86_64) "$binary" "$vectors" bls-official.bin bls-generated.bin ;;
        arm64) qemu-aarch64 "$binary" "$vectors" bls-official.bin bls-generated.bin ;;
        riscv64) qemu-riscv64 "$binary" "$vectors" bls-official.bin bls-generated.bin ;;
      esac
    done
  done
} > "$output/bls-key-validate-production.log"
python3 -I tests/runner/hmac_equal.py report --bls-key-validate
