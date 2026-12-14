#!/bin/sh
set -eu
runner_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
root=${KZG_CHALLENGE_CANDIDATE:-"$runner_dir/../.."}
cd "$root"
build=${KZG_CHALLENGE_BUILD:-build}
vectors=${KZG_CHALLENGE_VECTORS:-vectors}
mode=${1:-}
case "$mode" in
    ""|--direct-only|--production-only) ;;
    *) echo "invalid native test mode: $mode" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 -I "$root/tests/generator/kzg_challenge_native_vectors.py" > "$tmp/challenge.bin"
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    isa=${profile%-sha}
    suffix=${profile#"$isa"}
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; march="-march=x86-64"; set -- ;;
        arm64) target=aarch64-linux-gnu; march="-march=armv8-a"; set -- qemu-aarch64 -cpu max ;;
        riscv64) target=riscv64-linux-gnu; march="-march=rv64gc -mabi=lp64d"; set -- qemu-riscv64 ;;
    esac
    echo "linux-$profile"
    if [ "$mode" != "--production-only" ]; then
        archive="$build/linux-$isa/libasm-crypto$suffix.a"
        source=bls12381.s
        if [ "$profile" = x86_64-sha ]; then source=bls12381x.s; fi
        cat "$root/asm/core/$isa/$source" > "$tmp/source.s"
        printf '\n.global test_kzg_challenge\n.set test_kzg_challenge, crypto_kzg_challenge\n' >> "$tmp/source.s"
        clang --target="$target" $march -Iinclude -Iplatform/linux -I"$root/asm/core/$isa" \
            -c "$tmp/source.s" -o "$tmp/direct.o"
        clang --target="$target" $march -std=c11 -Wall -Wextra -Werror -O2 -static -fuse-ld=lld \
            -Iplatform/linux "$runner_dir/kzg_challenge_native.c" "$runner_dir/abi_$isa.s" "$tmp/direct.o" "$archive" -o "$tmp/direct"
        "$@" "$tmp/direct" < "$tmp/challenge.bin"
    fi
    if [ "$mode" != "--direct-only" ]; then
        "$@" "$build/linux-$isa/runner$suffix" "$vectors" kzg-official.bin kzg-generated.bin
    fi
done
