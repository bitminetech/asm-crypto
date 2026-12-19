#!/bin/sh
# Check the signer first-valid selection against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SelectionPaths:olean" "+$root.ARMUpdate:olean" "+$root.X86Update:olean" "+$root.RISCVUpdate:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSelectionPaths.lean >"$output/choice-axioms.log"
for name in SelectionPaths ARMUpdate X86Update RISCVUpdate; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SelectionPaths" "$output/choice-axioms.log" --lean-thread-stack-kb 400000
