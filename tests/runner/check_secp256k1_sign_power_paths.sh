#!/bin/sh
# Check the signer modular exponentiation and paired traces against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.PowerPaths:olean" "+$root.ARMPowerPath:olean" "+$root.X86PowerPath:olean" "+$root.RISCVPowerPath:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignPowerPaths.lean >"$output/power_paths-axioms.log"
for name in PowerPaths ARMPowerPath X86PowerPath RISCVPowerPath; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.PowerPaths" "$output/power_paths-axioms.log" --lean-thread-stack-kb 400000
