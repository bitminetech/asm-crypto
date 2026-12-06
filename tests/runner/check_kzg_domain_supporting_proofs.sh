#!/bin/sh
# Run with the pinned Lean toolchain and all seven target builds.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-domain-status.json" "$output/checked-equal-kzg-domain.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-domain-dependencies.json"
lake build +Proofs.KzgDomain:olean +Proofs.SailClaimAudit:olean
lake env lean lean/Proofs/KzgDomain/Vectors.lean > "$output/kzg-domain-vectors.log"
lake env lean tests/runner/lean/CheckKzgDomain.lean > "$output/kzg-domain-axioms.log"
python3 -I tests/runner/check_kzg_domain_linked_images.py > "$output/kzg-domain-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgDomain "$output/kzg-domain-axioms.log" > "$output/kzg-domain-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-domain
