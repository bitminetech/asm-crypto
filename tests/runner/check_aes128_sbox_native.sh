#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "${AES128_SBOX_CANDIDATE:-$root}"
build=${ASM_CRYPTO_BUILD:-build}
vectors=${AES128_SBOX_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
python3 -I "$root/tests/generator/aes128_sbox.py" "$scratch"
{
    for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
        isa=${profile%-sha}
        variant=${profile#"$isa"}
        case $isa in
            x86_64) target=x86_64-linux-gnu; bound=360; offset=0xd40; set -- ;;
            arm64) target=aarch64-linux-gnu; bound=288; offset=0x9e0; set -- qemu-aarch64 -cpu max ;;
            riscv64) target=riscv64-linux-gnu; bound=320; offset=0xe10; set -- qemu-riscv64 ;;
        esac
        directory="$build/linux-$isa"
        archive="$directory/libasm-crypto$variant.a"
        clang --target="$target" -static -fuse-ld=lld -std=c11 -O2 -Wall -Wextra -Werror \
            -Iplatform/linux "$root/tests/runner/aes128_sbox_abi.c" "$root/tests/runner/abi_$isa.s" \
            -DAES_SBOX_OFFSET="$offset" \
            "$archive" -o "$scratch/runner"
        echo "linux-$profile"
        (cd "$scratch" && "$@" ./runner "$bound" aes-sbox-fips.bin aes-sbox-independent.bin)
    done
} > "$output/aes128-sbox-direct.log"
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
} > "$output/aes128-sbox-production.log"
