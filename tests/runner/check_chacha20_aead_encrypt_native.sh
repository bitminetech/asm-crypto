#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${CHACHA20_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
python3 -I tests/runner/check_chacha20_aead_encrypt_vectors.py --build "$build" --vectors "$vectors" > "$output/chacha20-aead-encrypt-direct.log"
{
  for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    isa=${profile%-sha}
    runner="$build/linux-$isa/runner${profile#"$isa"}"
    echo "linux-$profile"
    case $isa in
      x86_64) set -- ;;
      arm64) set -- qemu-aarch64 -cpu max ;;
      riscv64) set -- qemu-riscv64 ;;
    esac
    "$@" "$runner" "$vectors" poly1305-rfc.bin poly1305-generated.bin \
      chacha20-poly1305-rfc.bin chacha20-poly1305-generated.bin chacha20-poly1305-wycheproof.bin
  done
} > "$output/chacha20-aead-encrypt-production.log"
