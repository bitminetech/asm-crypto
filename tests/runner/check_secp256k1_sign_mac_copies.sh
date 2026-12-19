#!/bin/sh
# Check the signer HMAC tag copies against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacCopies:olean" "+$root.ARMMacReplay:olean" "+$root.X86MacReplay:olean" "+$root.RISCVMacReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacCopies.lean >"$output/mac_copies-axioms.log"
for name in MacCopies ARMMacReplay X86MacReplay RISCVMacReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacCopies" "$output/mac_copies-axioms.log" --lean-thread-stack-kb 400000
