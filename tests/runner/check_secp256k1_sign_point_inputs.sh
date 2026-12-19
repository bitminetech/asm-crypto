#!/bin/sh
# Check the signer point routine contracts and coordinate data against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PointInputs:olean" "+$root.ARMPointValues:olean" "+$root.X86PointValues:olean" "+$root.RISCVPointValues:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPointInputs.lean >"$output/point_inputs-axioms.log"
for name in PointInputs ARMPointValues X86PointValues RISCVPointValues; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PointInputs" "$output/point_inputs-axioms.log" --lean-thread-stack-kb 400000
