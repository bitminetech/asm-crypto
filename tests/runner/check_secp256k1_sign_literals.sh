#!/bin/sh
# Check the signer generator and Montgomery literals against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.LiteralPaths:olean" "+$root.ARMLiteral:olean" "+$root.X86Literal:olean" "+$root.RISCVLiteral:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignLiteralPaths.lean >"$output/literals-axioms.log"
for name in LiteralPaths ARMLiteral X86Literal RISCVLiteral; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.LiteralPaths" "$output/literals-axioms.log" --lean-thread-stack-kb 400000
