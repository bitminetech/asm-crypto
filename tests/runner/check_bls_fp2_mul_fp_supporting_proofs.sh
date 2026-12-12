#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
ulimit -s 524288
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp2-mul-fp-status.json" "$output/checked-equal-bls-fp2-mul-fp.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp2-mul-fp-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp2-mul-fp-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp2MulFpStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp2MulFpVectors.lean > "$output/bls-fp2-mul-fp-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp2MulFpStandard.lean > "$output/bls-fp2-mul-fp-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp2MulFp.lean > "$output/bls-fp2-mul-fp-axioms.log"
python3 -I tests/runner/check_bls_fp2_mul_fp_standard_linked_images.py > "$output/bls-fp2-mul-fp-artifacts.json"
python3 -I tests/runner/test_bls_fp2_mul_fp_standard_linked_images.py > "$output/bls-fp2-mul-fp-mutations.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp2MulFpStandardEqual "$output/bls-fp2-mul-fp-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp2MulFpStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp2MulFpStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp2MulFpStandard.X86Equal > "$output/bls-fp2-mul-fp-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp2-mul-fp
