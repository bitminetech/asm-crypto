#!/bin/sh
# Check the signer combined table and initial HMAC state against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ConstantPaths:olean" "+$root.ARMConstantTrace:olean" "+$root.X86ConstantTrace:olean" "+$root.RISCVConstantTrace:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignConstantPaths.lean >"$output/constants-axioms.log"
for name in ConstantPaths ARMConstantTrace X86ConstantTrace RISCVConstantTrace; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ConstantPaths" "$output/constants-axioms.log" --lean-thread-stack-kb 400000
