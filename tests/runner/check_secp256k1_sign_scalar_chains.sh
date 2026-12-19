#!/bin/sh
# Check the signer nine scalar calls and combined traces against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ScalarChains:olean" "+$root.ARMScalarChain:olean" "+$root.X86ScalarChain:olean" "+$root.RISCVScalarChain:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignScalarChains.lean >"$output/scalar_chains-axioms.log"
for name in ScalarChains ARMScalarChain X86ScalarChain RISCVScalarChain; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ScalarChains" "$output/scalar_chains-axioms.log" --lean-thread-stack-kb 400000
