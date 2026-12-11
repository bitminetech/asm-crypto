#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-fr-neg-status.json" "$output/checked-equal-kzg-fr-neg.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-fr-neg-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-fr-neg --output lean --module-prefix Proofs.RISCV64.Generated --check
python3 -I tests/runner/test_kzg_fr_neg_registration.py
lake build +Proofs.KzgFrNegEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedKzgFrNeg.lean > "$output/kzg-fr-neg-typed.log"
lake env lean tests/runner/lean/KzgFrNegVectors.lean > "$output/kzg-fr-neg-vectors.log"
lake env lean tests/runner/lean/CheckKzgFrNeg.lean > "$output/kzg-fr-neg-axioms.log"
python3 -I tests/runner/check_kzg_fr_neg_linked_images.py > "$output/kzg-fr-neg-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgFrNegEqual "$output/kzg-fr-neg-axioms.log" > "$output/kzg-fr-neg-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-fr-neg
