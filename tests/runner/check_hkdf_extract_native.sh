#!/bin/sh
set -eu
runner_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
root=${HKDF_EXTRACT_CANDIDATE:-"$runner_dir/../.."}
cd "$root"
build=${HKDF_EXTRACT_BUILD:-build}
output=${HKDF_EXTRACT_NATIVE_OUTPUT:-"$build/verification"}
vectors=${HKDF_EXTRACT_VECTORS:-vectors}
mkdir -p "$output"
python3 -I "$runner_dir/test_hkdf_extract_native.py" --build "$build" --source-root "$root" > "$output/hkdf-extract-native.log"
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
    "$@" "$runner" "$vectors" hmac-wycheproof.bin hmac-generated.bin hkdf-wycheproof.bin hkdf-generated.bin
done > "$output/hkdf-extract-production.log"
