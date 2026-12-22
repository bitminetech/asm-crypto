#!/bin/sh
# Check the signer winner selection and paired copy loops against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ChoicePaths:olean" "+$root.ARMSelected:olean" "+$root.X86Selected:olean" "+$root.RISCVSelected:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignChoicePaths.lean >"$output/choice_paths-axioms.log"
for name in ChoicePaths ARMSelected X86Selected RISCVSelected; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ChoicePaths" "$output/choice_paths-axioms.log" --lean-thread-stack-kb 400000
