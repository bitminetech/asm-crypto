#!/bin/sh
# Use the five Linux profiles with a separate runner for each ISA.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${BLS_VECTORS:-vectors}
output="$build/verification"
mkdir -p "$output"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run tests/runner/lean/BlsEthAggregatePubkeysVectors.lean "$output/bls-eth-aggregate-pubkeys-inputs.bin" > "$output/bls-eth-aggregate-pubkeys-reference.log"
python3 -I tests/runner/check_bls_eth_aggregate_pubkeys_vectors.py --build "$build" --reference-input "$output/bls-eth-aggregate-pubkeys-inputs.bin" > "$output/bls-eth-aggregate-pubkeys-direct.log"
run_isa() {
    isa=$1
    shift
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
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/bls-eth-aggregate-pubkeys-production.log"
exit "$failed"
