#!/bin/sh
# Check the signer HMAC invocations against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacInvocations:olean" "+$root.ARMMacPair:olean" "+$root.X86MacPair:olean" "+$root.RISCVMacPair:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacInvocations.lean >"$output/mac_invoke-axioms.log"
for name in MacInvocations ARMMacPair X86MacPair RISCVMacPair; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacInvocations" "$output/mac_invoke-axioms.log" --lean-thread-stack-kb 400000
