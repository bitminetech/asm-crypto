#!/bin/sh
# Check the signer combined generator multiplication and affine conversion against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.GeneratorPaths:olean" "+$root.ARMGenerator:olean" "+$root.X86Generator:olean" "+$root.RISCVGenerator:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignGeneratorPaths.lean >"$output/generator-axioms.log"
for name in GeneratorPaths ARMGenerator X86Generator RISCVGenerator; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.GeneratorPaths" "$output/generator-axioms.log" --lean-thread-stack-kb 400000
