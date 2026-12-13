#!/bin/sh
# Run the direct ABI and production BLS vectors on every Linux profile.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${BLS_VECTORS:-vectors}
output="$build/verification"
mkdir -p "$output"
python3 -I tests/runner/check_bls_fp2_square_standard_vectors.py --build "$build" > "$output/bls-fp2-square-direct.log"
{
  for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    isa=${profile%-sha}
    runner="$build/linux-$isa/runner${profile#"$isa"}"
    echo "linux-$profile"
    case $isa in
      x86_64) "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
      arm64) qemu-aarch64 -cpu max "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
      riscv64) qemu-riscv64 "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
    esac
  done
} > "$output/bls-fp2-square-production.log"
