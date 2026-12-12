#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
vectors=${ED25519_SIGN_PRODUCTION_VECTORS:-vectors}
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    printf '%s\n' "linux-$profile"
    isa=${profile%-sha}
    variant=${profile#"$isa"}
    set -- "build/linux-$isa/runner$variant" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ed25519-generated.bin
    case "$isa" in
        x86_64) "$@" ;;
        arm64) qemu-aarch64 -cpu max "$@" ;;
        riscv64) qemu-riscv64 "$@" ;;
    esac
done
