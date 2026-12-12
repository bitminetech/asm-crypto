#!/bin/sh
# Run with the pinned Lean toolchain and all 13 linked profiles.
set -eu
cd "$(dirname "$0")/../.."
ulimit -s 524288
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp6-add-status.json" "$output/checked-equal-bls-fp6-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp6-add-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-fp6-add-standard --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.BlsFp6AddStandardEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFp6AddVectors.lean > "$output/bls-fp6-add-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFp6AddStandard.lean > "$output/bls-fp6-add-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFp6Add.lean > "$output/bls-fp6-add-axioms.log"
python3 -I tests/runner/check_bls_fp6_add_standard_linked_images.py > "$output/bls-fp6-add-artifacts.json"
python3 -I tests/runner/test_bls_fp6_add_standard_linked_images.py > "$output/bls-fp6-add-mutations.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFp6AddStandardEqual "$output/bls-fp6-add-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsFp6AddStandard.ARMEqual \
  --isa-module RISCV64 Proofs.BlsFp6AddStandard.RISCVEqual \
  --isa-module X86_64 Proofs.BlsFp6AddStandard.X86Equal > "$output/bls-fp6-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp6-add
