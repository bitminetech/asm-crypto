#!/bin/sh
# Check all Linux profiles at the Ed25519 public-key core ABI and through production.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
python3 -I tests/runner/test_ed25519_public_key_native.py > "$output/ed25519-public-key-native.log"
vectors=${ED25519_PUBLIC_KEY_PRODUCTION_VECTORS:-vectors}
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    isa=${profile%-sha}
    variant=${profile#"$isa"}
    runner="build/linux-$isa/runner$variant"
    chmod +x "$runner"
    case "$isa" in
        x86_64) "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ed25519-generated.bin ;;
        arm64) qemu-aarch64 -cpu max "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ed25519-generated.bin ;;
        riscv64) qemu-riscv64 "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ed25519-generated.bin ;;
    esac
done > "$output/ed25519-public-key-production.log"
