#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "${AES128_BITSLICE_CANDIDATE:-$root}"
build=${ASM_CRYPTO_BUILD:-build}
vectors=${AES128_BITSLICE_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
python3 -I "$root/tests/generator/aes128_bitslice.py" "$scratch"
{
    for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
        isa=${profile%-sha}
        variant=${profile#"$isa"}
        case $isa in
            x86_64) target=x86_64-linux-gnu; bound=40; offset=0x7e0; set -- ;;
            arm64) target=aarch64-linux-gnu; bound=0; offset=0x6a0; set -- qemu-aarch64 -cpu max ;;
            riscv64) target=riscv64-linux-gnu; bound=16; offset=0x9c0; set -- qemu-riscv64 ;;
        esac
        directory="$build/linux-$isa"
        archive="$directory/libasm-crypto$variant.a"
        clang --target="$target" -static -fuse-ld=lld -std=c11 -O2 -Wall -Wextra -Werror \
            -Iplatform/linux "$root/tests/runner/aes128_bitslice_abi.c" "$root/tests/runner/abi_$isa.s" \
            -DAES_BITSLICE_OFFSET="$offset" \
            "$archive" -o "$scratch/runner"
        echo "linux-$profile"
        (cd "$scratch" && "$@" ./runner "$bound" aes-bitslice-fips.bin aes-bitslice-independent.bin)
    done
} > "$output/aes128-bitslice-direct.log"
{
    for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
        isa=${profile%-sha}
        case $isa in
            x86_64) set -- ;;
            arm64) set -- qemu-aarch64 -cpu max ;;
            riscv64) set -- qemu-riscv64 ;;
        esac
        echo "linux-$profile"
        "$@" "$build/linux-$isa/runner${profile#"$isa"}" "$vectors" aes-kat.bin aes-ctr-generated.bin gcm-cavp.bin gcm-generated.bin gcm-wycheproof.bin
    done
} > "$output/aes128-bitslice-production.log"
