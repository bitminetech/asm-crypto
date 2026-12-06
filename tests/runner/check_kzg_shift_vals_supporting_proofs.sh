#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-shift-vals-status.json" "$output/checked-equal-kzg-shift-vals.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-shift-vals-dependencies.json"
lake build +Proofs.KzgShiftVals:olean +Proofs.SailClaimAudit:olean
lake env lean lean/Proofs/KzgShiftVals/Vectors.lean > "$output/kzg-shift-vals-vectors.log"
lake env lean tests/runner/lean/CheckKzgShiftVals.lean > "$output/kzg-shift-vals-axioms.log"
python3 -I tests/runner/check_kzg_shift_vals_linked_images.py > "$output/kzg-shift-vals-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgShiftVals "$output/kzg-shift-vals-axioms.log" > "$output/kzg-shift-vals-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-shift-vals
