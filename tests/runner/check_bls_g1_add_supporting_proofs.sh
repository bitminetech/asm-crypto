#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-add-status.json" "$output/checked-equal-bls-g1-add.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-add-dependencies.json"
lake build +Proofs.BlsG1AddCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/BlsG1AddVectors.lean > "$output/bls-g1-add-vectors.log"
lake env lean tests/runner/lean/ExpectedBlsG1AddCanonical.lean > "$output/bls-g1-add-statement.log"
: > "$output/bls-g1-add-axioms.log"
for isa in ARM RISCV X86 ADX; do
  lake env lean "tests/runner/lean/CheckBlsG1AddStandard${isa}.lean" >> "$output/bls-g1-add-axioms.log"
done
lake env lean tests/runner/lean/CheckBlsG1AddSail.lean > "$output/bls-g1-add-sail-audit.log"
python3 -I tests/runner/check_bls_g1_add_standard_images.py > "$output/bls-g1-add-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1AddCanonicalEqual "$output/bls-g1-add-axioms.log" > "$output/bls-g1-add-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-add
