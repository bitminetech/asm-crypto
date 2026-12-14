#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${POLY1305_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
python3 -I tests/runner/check_poly1305_init_vectors.py --build "$build" > "$output/poly1305-init-direct.log"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
run_isa() {
  isa=$1
  shift
  for profile in "$@"; do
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
}
run_isa x86_64 x86_64 x86_64-sha > "$tmp/x" & x=$!
run_isa arm64 arm64 arm64-sha > "$tmp/a" & a=$!
run_isa riscv64 riscv64 > "$tmp/r" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/poly1305-init-production.log"
exit "$failed"
