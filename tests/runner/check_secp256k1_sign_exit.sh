#!/bin/sh
# Check the signer return paths against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ExitPaths:olean" "+$root.ARMExitReplay:olean" "+$root.X86ExitReplay:olean" "+$root.RISCVExitReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignExitPaths.lean >"$output/exit-axioms.log"
for name in ExitPaths ARMExitReplay X86ExitReplay RISCVExitReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ExitPaths" "$output/exit-axioms.log" --lean-thread-stack-kb 400000
