#!/bin/sh
# Run inside the pinned build image after platform/build-all.sh.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for isa in x86_64 arm64 riscv64; do
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; march="-march=x86-64"; q="" ;;
        arm64) target=aarch64-linux-gnu; march="-march=armv8-a"; q=qemu-aarch64 ;;
        riscv64) target=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d"; q=qemu-riscv64 ;;
    esac
    cat "asm/core/$isa/bls12381.s" > "$tmp/source.s"
    printf "\n.global test_g1_mul\n.set test_g1_mul, crypto_bls_g1_mul\n" >> "$tmp/source.s"
    clang --target="$target" $march -Iinclude -Iplatform/linux -c "$tmp/source.s" -o "$tmp/bls.o"
    clang --target="$target" $march -O2 -static -fuse-ld=lld tests/runner/bls_g1_mul_internal.c \
        "$tmp/bls.o" "build/linux-$isa/libasm-crypto.a" -o "$tmp/test"
    echo "=== $isa"
    $q "$tmp/test"
done
