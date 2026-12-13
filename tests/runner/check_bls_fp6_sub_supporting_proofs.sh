#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
ulimit -s 524288
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-sub-status.json" "$output/checked-equal-bls-fp6-sub.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-sub-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp6-sub-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp6SubStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp6SubVectors.lean > "$output/bls-fp6-sub-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp6SubStandard.lean > "$output/bls-fp6-sub-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6Sub.lean > "$output/bls-fp6-sub-axioms.log"
python3 -I tests/runner/check_bls_fp6_sub_standard_linked_images.py > "$output/bls-fp6-sub-artifacts.json"
python3 -I tests/runner/test_bls_fp6_sub_standard_linked_images.py > "$output/bls-fp6-sub-mutations.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6SubStandardEqual "$output/bls-fp6-sub-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp6SubStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp6SubStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp6SubStandard.X86Equal > "$output/bls-fp6-sub-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-sub
