#!/bin/sh
# Check the signer point calls and frame geometry against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PointLaunch:olean" "+$root.ARMPointEntry:olean" "+$root.X86PointEntry:olean" "+$root.RISCVPointEntry:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPointLaunch.lean >"$output/point_launch-axioms.log"
for name in PointLaunch ARMPointEntry X86PointEntry RISCVPointEntry; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PointLaunch" "$output/point_launch-axioms.log" --lean-thread-stack-kb 400000
