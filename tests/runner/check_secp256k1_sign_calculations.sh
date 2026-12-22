#!/bin/sh
# Check the signer coordinate reduction and full scalar calculation against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.Calculations:olean" "+$root.ARMCalculation:olean" "+$root.X86Calculation:olean" "+$root.RISCVCalculation:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignCalculations.lean >"$output/calculations-axioms.log"
for name in Calculations ARMCalculation X86Calculation RISCVCalculation; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.Calculations" "$output/calculations-axioms.log" --lean-thread-stack-kb 400000
