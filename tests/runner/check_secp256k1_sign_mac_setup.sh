#!/bin/sh
# Check the signer HMAC setup against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.MacSetupPaths:olean" "+$root.ARMMacSetupReplay:olean" "+$root.X86MacSetupReplay:olean" "+$root.RISCVMacSetupReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignMacSetupPaths.lean >"$output/mac_setup-axioms.log"
for name in MacSetupPaths ARMMacSetupReplay X86MacSetupReplay RISCVMacSetupReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.MacSetupPaths" "$output/mac_setup-axioms.log" --lean-thread-stack-kb 400000
