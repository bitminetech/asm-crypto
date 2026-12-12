#!/bin/sh
# Run the direct ABI cases and production calls on all five Linux profiles.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
for isa in x86_64 arm64 riscv64; do
    python3 -B tests/runner/test_ed25519_point_decode_native.py --isa "$isa"
done > "$output/ed25519-point-decode-native.log"
vectors=${ED25519_POINT_DECODE_PRODUCTION_VECTORS:-vectors}
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    isa=${profile%-sha}
    suffix=${profile#"$isa"}
    runner="build/linux-$isa/runner$suffix"
    case "$isa" in
        x86_64) "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ;;
        arm64) qemu-aarch64 -cpu max "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ;;
        riscv64) qemu-riscv64 "$runner" "$vectors" ed25519-rfc8032.bin ed25519-wycheproof.bin ;;
    esac
done > "$output/ed25519-point-decode-production.log"
