#!/bin/sh
# Check the signer paired signer executions against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SignerPaths:olean" "+$root.ARMWhole:olean" "+$root.X86Whole:olean" "+$root.RISCVWhole:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSignerPaths.lean >"$output/signer_paths-axioms.log"
for name in SignerPaths ARMWhole X86Whole RISCVWhole; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SignerPaths" "$output/signer_paths-axioms.log" --lean-thread-stack-kb 400000
