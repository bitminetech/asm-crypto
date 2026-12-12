#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-key-validate-point-status.json" "$output/checked-equal-bls-key-validate-point.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-key-validate-point-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-key-validate-point --output lean --module-prefix Proofs.RISCV64.Generated --check > "$output/bls-key-validate-point-sail-image.log"
lake build +Proofs.BlsKeyValidatePointEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsKeyValidatePoint.lean > "$output/bls-key-validate-point-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsKeyValidatePoint.lean > "$output/bls-key-validate-point-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsKeyValidatePointEqual "$output/bls-key-validate-point-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsKeyValidatePoint.ARMEqual \
  --isa-module RISCV64 Proofs.BlsKeyValidatePoint.RISCVEqual \
  --isa-module X86_64 Proofs.BlsKeyValidatePoint.X86Equal > "$output/bls-key-validate-point-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsKeyValidatePoint.ARMFPCR \
  Crypto.BlsKeyValidatePoint.ARM64.FramedSchedule.preservesFPCR \
  Crypto.BlsKeyValidatePoint.ARM64.referenceWithFPCR \
  Crypto.BlsKeyValidatePoint.ARM64.pairedWithFPCR > "$output/bls-key-validate-point-fpcr-kernel.log" 2>&1
python3 -I tests/runner/test_bls_key_validate_point_linked_mutations.py > "$output/bls-key-validate-point-mutations.log"
python3 -I tests/runner/test_bls_key_validate_point_native.py > "$output/bls-key-validate-point-direct.log"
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
} > "$output/bls-key-validate-point-production.log"
python3 -I tests/runner/hmac_equal.py report --bls-key-validate-point
