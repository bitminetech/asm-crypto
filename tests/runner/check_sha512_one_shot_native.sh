#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
python3 -I tests/runner/test_sha512_one_shot_native.py > "$output/sha512-one-shot-native.log"
vectors=${SHA512_ONE_SHOT_PRODUCTION_VECTORS:-vectors}
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    isa=${profile%-sha}
    variant=${profile#"$isa"}
    runner="build/linux-$isa/runner$variant"
    chmod +x "$runner"
    case "$isa" in
        x86_64) "$runner" "$vectors" sha512-cavp.bin sha512-generated.bin ;;
        arm64) qemu-aarch64 -cpu max "$runner" "$vectors" sha512-cavp.bin sha512-generated.bin ;;
        riscv64) qemu-riscv64 "$runner" "$vectors" sha512-cavp.bin sha512-generated.bin ;;
    esac
done > "$output/sha512-one-shot-production.log"
