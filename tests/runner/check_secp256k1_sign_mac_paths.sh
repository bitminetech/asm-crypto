#!/bin/sh
# Check the signer HMAC launch, child execution and return traces against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacPaths:olean" "+$root.ARMMacEnd:olean" "+$root.X86MacEnd:olean" "+$root.RISCVMacEnd:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacPaths.lean >"$output/mac_paths-axioms.log"
for name in MacPaths ARMMacEnd X86MacEnd RISCVMacEnd; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacPaths" "$output/mac_paths-axioms.log" --lean-thread-stack-kb 400000
