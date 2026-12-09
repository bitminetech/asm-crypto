#!/bin/sh
# RISC-V candidate-only gate; this does not attest ARM, x86, or ADX equal.
set -eu
cd "$(dirname "$0")/../.."
: "${BLS_G1_DOUBLE_RISCV_PIN:?provide the independently selected external candidate pin}"
: "${BLS_G1_DOUBLE_RISCV_PIN_SHA256:?provide the independently selected pin digest}"
python3 -I tests/runner/verify_bls_g1_double_standard_riscv_candidate.py "$PWD" "$BLS_G1_DOUBLE_RISCV_PIN" "$BLS_G1_DOUBLE_RISCV_PIN_SHA256"
output=build/verification/bls-g1-double-standard-riscv
mkdir -p "$output"
python3 -I tests/runner/check_lean_dependencies.py > "$output/dependencies.json"
lake build +Proofs.BlsG1Double.RISCVStandardEqual:olean
lake env lean tests/runner/lean/CheckBlsG1DoubleStandardRISCV.lean > "$output/statement-axioms.log"
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.BlsG1Double.RISCVStandardEqual Crypto.BlsG1Double.Standard.RISCV64.bls_g1_double_standard.equal > "$output/kernel-RISCV.log" 2>&1
python3 tests/runner/check_bls_g1_double_standard_images.py > "$output/images.json"
if [ "${BLS_G1_DOUBLE_STANDARD_DOCKER:-0}" = 1 ]; then
  sudo -n docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/src" asm-crypto-fv-pinned python3 tests/runner/check_bls_g1_double_standard_vectors.py > "$output/vectors.log"
else
  python3 tests/runner/check_bls_g1_double_standard_vectors.py > "$output/vectors.log"
fi
