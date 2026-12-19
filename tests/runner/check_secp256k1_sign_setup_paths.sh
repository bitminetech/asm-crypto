#!/bin/sh
# Check the signer setup grants against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.SetupPaths:olean" "+$root.ARMAfterTest:olean" "+$root.X86AfterTest:olean" "+$root.RISCVAfterTest:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignSetupPaths.lean >"$output/setup_paths-axioms.log"
for name in SetupPaths ARMAfterTest X86AfterTest RISCVAfterTest; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.SetupPaths" "$output/setup_paths-axioms.log" --lean-thread-stack-kb 400000
