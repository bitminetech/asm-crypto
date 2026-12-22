#!/bin/sh
# Check the signer loop control against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ControlPaths:olean" "+$root.ARMControlReplay:olean" "+$root.X86ControlReplay:olean" "+$root.RISCVControlReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignControlPaths.lean >"$output/control-axioms.log"
for name in ControlPaths ARMControlReplay X86ControlReplay RISCVControlReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ControlPaths" "$output/control-axioms.log" --lean-thread-stack-kb 400000
