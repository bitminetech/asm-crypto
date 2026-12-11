#!/bin/sh
# Run with pinned Lean and LLVM and all thirteen target profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-in-subgroup-status.json" "$output/checked-equal-bls-g1-in-subgroup.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-in-subgroup-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image bls-g1-in-subgroup --output lean --module-prefix Proofs.RISCV64.Generated --check > "$output/bls-g1-in-subgroup-sail-image.log"
lake build +Proofs.BlsG1InSubgroupEqual:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsG1InSubgroup.lean > "$output/bls-g1-in-subgroup-statement.log"
lake env lean --tstack=400000 tests/runner/lean/CheckBlsG1InSubgroup.lean > "$output/bls-g1-in-subgroup-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1InSubgroupEqual "$output/bls-g1-in-subgroup-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.BlsG1InSubgroup.ARMEqual \
  --isa-module RISCV64 Proofs.BlsG1InSubgroup.RISCVEqual \
  --isa-module X86_64 Proofs.BlsG1InSubgroup.X86Equal > "$output/bls-g1-in-subgroup-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-in-subgroup
