#!/bin/sh
# Run the production vectors plus direct ABI and overlapping-input checks.
set -eu
cd "$(dirname "$0")/../.."
vectors=${ED25519_VERIFY_PRODUCTION_VECTORS:-vectors}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    isa=${profile%-sha}
    variant=${profile#"$isa"}
    dir=build/linux-$isa
    case "$isa" in
        x86_64) target=x86_64-linux-gnu march=x86-64 stack=1840 ;;
        arm64) target=aarch64-linux-gnu march=armv8-a stack=1920 ;;
        riscv64) target=riscv64-linux-gnu march=rv64gc stack=2000 ;;
    esac
    clang --target="$target" -march="$march" -DVERIFY_STACK_LIMIT="$stack" \
        -O2 -Wall -Wextra -Werror -static -fuse-ld=lld tests/runner/ed25519_verify_abi.c \
        -I platform/linux "tests/runner/abi_$isa.s" "$dir/libasm-crypto$variant.a" -o "$work/verify"
    for executable in "$work/verify" "$dir/runner$variant"; do
        set -- "$executable"
        if [ "$executable" != "$work/verify" ]; then
            set -- "$@" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ed25519-generated.bin
        fi
        case "$isa" in
            x86_64) "$@" ;;
            arm64) qemu-aarch64 -cpu max "$@" ;;
            riscv64) qemu-riscv64 "$@" ;;
        esac
    done
done
