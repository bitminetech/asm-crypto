#!/bin/sh
# Check the signer candidate generation, arithmetic and conditional storage against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.CandidateExecutions:olean" "+$root.ARMDrawPath:olean" "+$root.X86DrawPath:olean" "+$root.RISCVDrawPath:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignCandidateExecutions.lean >"$output/candidate_executions-axioms.log"
for name in CandidateExecutions ARMDrawPath X86DrawPath RISCVDrawPath; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.CandidateExecutions" "$output/candidate_executions-axioms.log" --lean-thread-stack-kb 400000
