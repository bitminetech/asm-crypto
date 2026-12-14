#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "${AES128_ENCRYPT4_CANDIDATE:-$root}"
build=${ASM_CRYPTO_BUILD:-build}
vectors=${AES128_ENCRYPT4_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT HUP INT TERM
python3 -I "$root/tests/generator/aes128_encrypt4.py" "$scratch"
{
    for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
        isa=${profile%-sha}
        variant=${profile#"$isa"}
        case $isa in
            x86_64) target=x86_64-linux-gnu; bound=424; offset=0x750; set -- ;;
            arm64) target=aarch64-linux-gnu; bound=384; offset=0x5f0; set -- qemu-aarch64 -cpu max ;;
            riscv64) target=riscv64-linux-gnu; bound=432; offset=0x910; set -- qemu-riscv64 ;;
        esac
        directory="$build/linux-$isa"
        archive="$directory/libasm-crypto$variant.a"
        clang --target="$target" -static -fuse-ld=lld -std=c11 -O2 -Wall -Wextra -Werror \
            -Iplatform/linux "$root/tests/runner/aes128_encrypt4_abi.c" "$root/tests/runner/abi_$isa.s" \
            -DAES_ENCRYPT4_OFFSET="$offset" \
            "$archive" -o "$scratch/runner"
        echo "linux-$profile"
        (cd "$scratch" && "$@" ./runner "$bound" aes-encrypt4-nist.bin aes-encrypt4-independent.bin)
    done
} > "$output/aes128-encrypt4-direct.log"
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
} > "$output/aes128-encrypt4-production.log"
