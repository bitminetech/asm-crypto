#!/bin/sh
# Run with the pinned Lean toolchain and all thirteen linked profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/bls-fp-from-bytes64-status.json" "$output/checked-equal-bls-fp-from-bytes64.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/bls-fp-from-bytes64-dependencies.json"
lake build +Proofs.BlsFpFromBytes64Equal:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/BlsFpFromBytes64Vectors.lean > "$output/bls-fp-from-bytes64-vectors.log"
lake env lean --tstack=400000 tests/runner/lean/ExpectedBlsFpFromBytes64.lean
lake env lean --tstack=400000 tests/runner/lean/CheckBlsFpFromBytes64.lean > "$output/bls-fp-from-bytes64-axioms.log"
python3 -I tests/runner/check_bls_fp_from_bytes64_linked_images.py > "$output/bls-fp-from-bytes64-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.BlsFpFromBytes64Equal "$output/bls-fp-from-bytes64-axioms.log" > "$output/bls-fp-from-bytes64-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --bls-fp-from-bytes64
