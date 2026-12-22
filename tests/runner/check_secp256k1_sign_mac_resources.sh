#!/bin/sh
# Check the signer HMAC image preservation and callable environments against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacResources:olean" "+$root.ARMMacBridge:olean" "+$root.X86MacBridge:olean" "+$root.RISCVMacBridge:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacResources.lean >"$output/mac_resources-axioms.log"
for name in MacResources ARMMacBridge X86MacBridge RISCVMacBridge; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacResources" "$output/mac_resources-axioms.log" --lean-thread-stack-kb 400000
