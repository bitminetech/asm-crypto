#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the BLS vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-mul-v-status.json" "$output/checked-equal-bls-fp6-mul-v.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-mul-v-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp6-mul-v-standard --output lean --module-prefix Proofs.RISCV64.Generated --check > "$output/bls-fp6-mul-v-sail-image.log"
lake build +Proofs.BlsFp6MulVStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp6MulVStandard.lean > "$output/bls-fp6-mul-v-statement.log"
lake env lean --tstack=400000 tests/runner/lean/BlsFp6MulVVectors.lean > "$output/bls-fp6-mul-v-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6MulV.lean > "$output/bls-fp6-mul-v-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6MulVStandardEqual "$output/bls-fp6-mul-v-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp6MulVStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp6MulVStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp6MulVStandard.X86Equal > "$output/bls-fp6-mul-v-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.BlsFp6MulVStandard.ARMFPCR \
  Crypto.BlsFp6MulVStandard.ARM64.FramedSchedule.preservesFPCR > "$output/bls-fp6-mul-v-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_bls_fp6_mul_v_standard_linked_images.py > "$output/bls-fp6-mul-v-artifacts.json"
python3 -I tests/runner/test_bls_fp6_mul_v_standard_linked_images.py > "$output/bls-fp6-mul-v-mutations.log"
tests/runner/check_bls_fp6_mul_v_standard_native.sh
python3 -I tests/runner/hmac_equal.py report --bls-fp6-mul-v
