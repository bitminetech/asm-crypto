#!/bin/sh
# Check the signer scalar addition and multiplication effects against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.LeafResults:olean" "+$root.ARMLeafEffect:olean" "+$root.X86LeafEffect:olean" "+$root.RISCVLeafEffect:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignLeafResults.lean >"$output/leaf_results-axioms.log"
for name in LeafResults ARMLeafEffect X86LeafEffect RISCVLeafEffect; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.LeafResults" "$output/leaf_results-axioms.log" --lean-thread-stack-kb 400000
