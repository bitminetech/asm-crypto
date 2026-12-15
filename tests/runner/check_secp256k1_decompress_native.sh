#!/bin/sh
# Use the five Linux profiles with a separate runner for each ISA.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${SECP256K1_VECTORS:-vectors}
output="$build/verification"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I tests/runner/check_secp256k1_decompress_vectors.py --build "$build" --reference-input "$tmp/records" > "$output/secp256k1-decompress-direct.log"
lake env lean --run tests/runner/lean/Secp256k1DecompressVectors.lean "$tmp/records" > "$output/secp256k1-decompress-reference.log"
run_isa() {
    isa=$1
    shift
    for profile in "$@"; do
        runner="$build/linux-$isa/runner${profile#"$isa"}"
        echo "linux-$profile"
        case "$isa" in
            x86_64) "$runner" "$vectors" secp256k1-generated.bin ecdsa-wycheproof.bin ;;
            arm64) qemu-aarch64 -cpu max "$runner" "$vectors" secp256k1-generated.bin ecdsa-wycheproof.bin ;;
            riscv64) qemu-riscv64 "$runner" "$vectors" secp256k1-generated.bin ecdsa-wycheproof.bin ;;
        esac
    done
}
run_isa x86_64 x86_64 x86_64-sha > "$tmp/x" & x=$!
run_isa arm64 arm64 arm64-sha > "$tmp/a" & a=$!
run_isa riscv64 riscv64 > "$tmp/r" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/secp256k1-decompress-production.log"
exit "$failed"
