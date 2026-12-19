#!/bin/sh
# Check the signer scalar leaf replays, public traces and restored registers against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.LeafReplayPaths:olean" "+$root.ARMLeafSaved:olean" "+$root.X86LeafSaved:olean" "+$root.RISCVLeafSaved:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignLeafReplayPaths.lean >"$output/leaf_replay-axioms.log"
for name in LeafReplayPaths ARMLeafSaved X86LeafSaved RISCVLeafSaved; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.LeafReplayPaths" "$output/leaf_replay-axioms.log" --lean-thread-stack-kb 400000
