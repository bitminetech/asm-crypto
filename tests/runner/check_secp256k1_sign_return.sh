#!/bin/sh
# Check the signer return paths against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ReturnPaths:olean" "+$root.ARMReturn:olean" "+$root.X86Return:olean" "+$root.RISCVReturn:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignReturnPaths.lean >"$output/return-axioms.log"
for name in ReturnPaths ARMReturn X86Return RISCVReturn; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ReturnPaths" "$output/return-axioms.log" --lean-thread-stack-kb 400000
