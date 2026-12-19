#!/bin/sh
# Check the signer paired point multiplications and affine conversions against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PointPairs:olean" "+$root.ARMPointPair:olean" "+$root.X86PointPair:olean" "+$root.RISCVPointPair:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPointPairs.lean >"$output/point_pairs-axioms.log"
for name in PointPairs ARMPointPair X86PointPair RISCVPointPair; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PointPairs" "$output/point_pairs-axioms.log" --lean-thread-stack-kb 400000
