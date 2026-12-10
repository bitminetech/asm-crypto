#!/bin/sh
# x86 baseline candidate-only gate; this does not attest ARM, RISC-V, or ADX equal.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_G1_DOUBLE_X86_PIN:?provide the independently selected external candidate pin}"
: "${BLS_G1_DOUBLE_X86_PIN_SHA256:?provide the independently selected pin digest}"
python3 -I tests/runner/verify_bls_g1_double_standard_x86_candidate.py "$PWD" "$BLS_G1_DOUBLE_X86_PIN" "$BLS_G1_DOUBLE_X86_PIN_SHA256"
output=build/verification/bls-g1-double-standard-x86
mkdir -p "$output"
python3 -I tests/runner/check_lean_dependencies.py > "$output/dependencies.json"
lake build +Proofs.BlsG1Double.X86StandardEqual:olean
lake env lean tests/runner/lean/CheckBlsG1DoubleStandardX86.lean > "$output/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG1Double.X86StandardEqual Crypto.BlsG1Double.Standard.X86_64.bls_g1_double_standard.equal > "$output/kernel-X86.log" 2>&1
python3 tests/runner/check_bls_g1_double_standard_images.py > "$output/images.json"
if [ "${BLS_G1_DOUBLE_STANDARD_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" asm-crypto-fv-pinned python3 tests/runner/check_bls_g1_double_standard_vectors.py > "$output/vectors.log"
else
  python3 tests/runner/check_bls_g1_double_standard_vectors.py > "$output/vectors.log"
fi
