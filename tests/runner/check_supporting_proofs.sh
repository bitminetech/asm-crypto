#!/bin/sh
# Check the reference, ARM64 and x86-64 proofs, axioms, fresh kernel replay, vectors
# and artifacts. CI then checks the external statement pin and issues the
# checked receipt. Run with pinned Lean 4.29.1 after dependency/cache setup.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
vectors=${1:?usage: check_supporting_proofs.sh VECTOR_DIRECTORY}
mkdir -p build/verification
rm -f build/verification/status.json build/verification/axioms.log \
  build/verification/reference-vectors.log build/verification/arm64-model-check.log
if [ -n "${ASM_CRYPTO_LEGACY_SHA_REPLAY:-}" ]; then
  python3 -I tests/runner/legacy_sha256_replay.py vectors "$vectors"
  python3 -I tests/runner/legacy_sha256_replay.py run Proofs > build/verification/kernel.log 2>&1
else
  case "$(lean --version)" in
    'Lean (version 4.29.1,'*) ;;
    *) echo 'Expected pinned Lean 4.29.1' >&2; exit 1 ;;
  esac
  python3 -I tests/runner/check_lean_dependencies.py > build/verification/dependencies.json
  lake build +Reference:olean +Proofs:olean reference-vectors arm64-model-check
  .lake/build/bin/arm64-model-check > build/verification/arm64-model-check.log
  python3 -I tests/runner/test_reference_vectors.py "$vectors"
  lake env lean tests/runner/lean/CheckProofs.lean > build/verification/axioms.log
  python3 -I tests/runner/test_proof_audit.py
  python3 -I tests/runner/legacy_sha256_replay.py run Proofs > build/verification/kernel.log 2>&1
  .lake/build/bin/reference-vectors \
    "$vectors/cavp-short.bin" "$vectors/cavp-long.bin" "$vectors/boundary.bin" \
    "$vectors/acvp-aft.bin" "$vectors/cavp-monte.bin" "$vectors/acvp-mct.bin" \
    "$vectors/acvp-ldt.bin" > build/verification/reference-vectors.log
fi
python3 -I tests/runner/test_equal_pin.py
python3 -I tests/runner/check_arm64_artifacts.py > build/verification/arm64-artifacts.json
python3 -I tests/runner/test_arm64_artifacts.py
python3 -I tests/runner/check_x86_sha256_artifacts.py > build/verification/x86-sha256-artifacts.json
python3 -I tests/runner/test_x86_sha256_artifacts.py
python3 -I tests/runner/report_supporting_proofs.py
echo 'Reference, proof, kernel replay, vector and artifact checks passed.'
