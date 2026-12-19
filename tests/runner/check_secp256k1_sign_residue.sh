#!/bin/sh
# Check the signer affine x reductions against the decoded instruction slices.
set -eu
cd "$(dirname "$0")/../.."
output=${ASM_CRYPTO_BUILD:-build}/verification/secp256k1
mkdir -p "$output"
ulimit -s 524288
root=Proofs.Secp256k1Sign
lake build "+$root.ResiduePaths:olean" "+$root.ARMResidueReplay:olean" "+$root.X86ResidueReplay:olean" "+$root.RISCVResidueReplay:olean"
lake env lean --tstack=400000 tests/runner/lean/CheckSecp256k1SignResiduePaths.lean >"$output/residue-axioms.log"
for name in ResiduePaths ARMResidueReplay X86ResidueReplay RISCVResidueReplay; do
    lake env leanchecker "$root.$name"
done
python3 -I tests/runner/replay_audited_proofs.py "$root.ResiduePaths" "$output/residue-axioms.log" --lean-thread-stack-kb 400000
