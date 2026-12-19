#!/bin/sh
# Check the signer linked HMAC calls, frame and access preservation against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacCycles:olean" "+$root.ARMMacKeep:olean" "+$root.X86MacKeep:olean" "+$root.RISCVMacKeep:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacCycles.lean >"$output/mac_cycles-axioms.log"
for name in MacCycles ARMMacKeep X86MacKeep RISCVMacKeep; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacCycles" "$output/mac_cycles-axioms.log" --lean-thread-stack-kb 400000
