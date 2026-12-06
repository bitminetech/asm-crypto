#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-cell-indices-status.json" "$output/checked-equal-kzg-cell-indices.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-cell-indices-dependencies.json"
lake build +Proofs.KzgCellIndices:olean +Proofs.SailClaimAudit:olean
lake env lean --run tests/runner/lean/KzgCellIndicesVectors.lean > "$output/kzg-cell-indices-vectors.log"
lake env lean tests/runner/lean/CheckKzgCellIndices.lean > "$output/kzg-cell-indices-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgCellIndices "$output/kzg-cell-indices-axioms.log" > "$output/kzg-cell-indices-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-cell-indices
