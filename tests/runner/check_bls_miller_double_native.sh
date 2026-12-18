#!/bin/sh
# Use the five Linux profiles with a separate runner for each ISA.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${BLS_VECTORS:-vectors}
output=${ASM_CRYPTO_VERIFICATION_OUTPUT:-"$build/verification"}
mkdir -p "$output"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
run_isa() {
    isa=$1
    shift
    python3 -I tests/runner/test_bls_miller_native.py --step double --build "$build" --isa "$isa" > "$tmp/direct-$isa"
    for profile in "$@"; do
        runner="$build/linux-$isa/runner${profile#"$isa"}"
        echo "linux-$profile"
        case "$isa" in
            x86_64) "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
            arm64) qemu-aarch64 -cpu max "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
            riscv64) qemu-riscv64 "$runner" "$vectors" bls-generated.bin bls-official.bin ;;
        esac
    done
}
run_isa x86_64 x86_64 x86_64-sha > "$tmp/x" & x=$!
run_isa arm64 arm64 arm64-sha > "$tmp/a" & a=$!
run_isa riscv64 riscv64 > "$tmp/r" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
test "$failed" -eq 0 || exit 1
cat "$tmp/direct-x86_64" "$tmp/direct-arm64" "$tmp/direct-riscv64" > "$output/bls-miller-double-direct.log"
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/bls-miller-double-production.log"
