#!/bin/sh
# Check the signer scalar arithmetic executions and paired traces against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.LeafPaths:olean" "+$root.ARMLeafPath:olean" "+$root.X86LeafPath:olean" "+$root.RISCVLeafPath:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignLeafPaths.lean >"$output/leaf_paths-axioms.log"
for name in LeafPaths ARMLeafPath X86LeafPath RISCVLeafPath; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.LeafPaths" "$output/leaf_paths-axioms.log" --lean-thread-stack-kb 400000
