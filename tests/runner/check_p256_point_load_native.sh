#!/bin/sh
# Use the five Linux profiles with a separate runner for each ISA.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${BLS_VECTORS:-vectors}
output="$build/verification"
python3 -I tests/runner/check_p256_point_load_vectors.py --build "$build" > "$output/p256-point-load-direct.log"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
run_isa() {
    isa=$1
    shift
    for profile in "$@"; do
        runner="$build/linux-$isa/runner${profile#"$isa"}"
        echo "linux-$profile"
        case "$isa" in
            x86_64) "$runner" "$vectors" p256-cavp.bin p256-ecdh-cavp.bin p256-ecdh-generated.bin p256-ecdh-wycheproof.bin p256-generated.bin p256-rfc5903.bin p256-rfc6979.bin p256-wycheproof.bin ;;
            arm64) qemu-aarch64 -cpu max "$runner" "$vectors" p256-cavp.bin p256-ecdh-cavp.bin p256-ecdh-generated.bin p256-ecdh-wycheproof.bin p256-generated.bin p256-rfc5903.bin p256-rfc6979.bin p256-wycheproof.bin ;;
            riscv64) qemu-riscv64 "$runner" "$vectors" p256-cavp.bin p256-ecdh-cavp.bin p256-ecdh-generated.bin p256-ecdh-wycheproof.bin p256-generated.bin p256-rfc5903.bin p256-rfc6979.bin p256-wycheproof.bin ;;
        esac
    done
}
run_isa x86_64 x86_64 x86_64-sha > "$tmp/x" & x=$!
run_isa arm64 arm64 arm64-sha > "$tmp/a" & a=$!
run_isa riscv64 riscv64 > "$tmp/r" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/p256-point-load-production.log"
exit "$failed"
