#!/bin/sh
# Check the signer bounded signing loop and paired execution against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.LoopPaths:olean" "+$root.ARMLoop:olean" "+$root.X86Loop:olean" "+$root.RISCVLoop:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignLoopPaths.lean >"$output/loop_paths-axioms.log"
for name in LoopPaths ARMLoop X86Loop RISCVLoop; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.LoopPaths" "$output/loop_paths-axioms.log" --lean-thread-stack-kb 400000
