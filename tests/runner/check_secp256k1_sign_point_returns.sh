#!/bin/sh
# Check the signer point returns and memory preservation against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PointReturns:olean" "+$root.ARMPointKeep:olean" "+$root.X86PointKeep:olean" "+$root.RISCVPointKeep:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPointReturns.lean >"$output/point_returns-axioms.log"
for name in PointReturns ARMPointKeep X86PointKeep RISCVPointKeep; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PointReturns" "$output/point_returns-axioms.log" --lean-thread-stack-kb 400000
