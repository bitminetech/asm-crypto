#!/bin/sh
# Check the signer code, table and stack preservation through point calls against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PointResources:olean" "+$root.ARMStablePoint:olean" "+$root.X86StablePoint:olean" "+$root.RISCVStablePoint:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPointResources.lean >"$output/point_resources-axioms.log"
for name in PointResources ARMStablePoint X86StablePoint RISCVStablePoint; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PointResources" "$output/point_resources-axioms.log" --lean-thread-stack-kb 400000
