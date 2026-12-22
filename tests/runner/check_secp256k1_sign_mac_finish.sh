#!/bin/sh
# Check the signer HMAC returns against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacReturns:olean" "+$root.ARMMacFinish:olean" "+$root.X86MacFinish:olean" "+$root.RISCVMacFinish:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacReturns.lean >"$output/mac_finish-axioms.log"
for name in MacReturns ARMMacFinish X86MacFinish RISCVMacFinish; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacReturns" "$output/mac_finish-axioms.log" --lean-thread-stack-kb 400000
