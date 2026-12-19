#!/bin/sh
# Check the signer scalar call arguments, machine values and initialization bounds against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ScalarSites:olean" "+$root.ARMScalarBindings:olean" "+$root.X86ScalarBindings:olean" "+$root.RISCVScalarBindings:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignScalarSites.lean >"$output/scalar_sites-axioms.log"
for name in ScalarSites ARMScalarBindings X86ScalarBindings RISCVScalarBindings; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ScalarSites" "$output/scalar_sites-axioms.log" --lean-thread-stack-kb 400000
