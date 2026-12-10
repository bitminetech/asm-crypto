#!/bin/sh
# Run with pinned Lean and LLVM and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-g1-double-status.json" "$output/checked-equal-bls-g1-double.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-g1-double-dependencies.json"
lake build +Proofs.BlsG1DoubleCanonicalEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedBlsG1DoubleCanonical.lean > "$output/bls-g1-double-statement.log"
: > "$output/bls-g1-double-axioms.log"
for isa in ARM RISCV X86 ADX; do
  lake env lean "tests/runner/lean/CheckBlsG1DoubleStandard${isa}.lean" >> "$output/bls-g1-double-axioms.log"
done
lake env lean tests/runner/lean/CheckBlsG1DoubleSail.lean > "$output/bls-g1-double-sail-audit.log"
python3 -I tests/runner/check_bls_g1_double_standard_images.py > "$output/bls-g1-double-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsG1DoubleCanonicalEqual "$output/bls-g1-double-axioms.log" > "$output/bls-g1-double-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-g1-double
