#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
build=${SHA256_BUILD:-build}
output=${SHA256_NATIVE_OUTPUT:-"$build/verification"}
mkdir -p "$output"
python3 -I tests/runner/test_sha256_native.py --build "$build" > "$output/sha256-native.log"
vectors=${SHA256_PRODUCTION_VECTORS:-vectors}
for profile in x86_64 x86_64-sha arm64 arm64-sha riscv64; do
    echo "linux-$profile"
    isa=${profile%-sha}
    runner="$build/linux-$isa/runner${profile#"$isa"}"
    chmod +x "$runner"
    case "$isa" in
        x86_64) set -- ;;
        arm64) set -- qemu-aarch64 -cpu max ;;
        riscv64) set -- qemu-riscv64 ;;
    esac
    "$@" "$runner" "$vectors" cavp-short.bin cavp-long.bin cavp-monte.bin acvp-aft.bin acvp-mct.bin acvp-ldt.bin boundary.bin
done > "$output/sha256-production.log"
test "$(grep -c '^PASS abi crypto_sha256:' "$output/sha256-production.log")" -eq 5
