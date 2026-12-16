#!/bin/sh
# Use the five Linux profiles with a separate runner for each ISA.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
vectors=${KZG_VECTORS:-vectors}
output="$build/verification"
mkdir -p "$output"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake env lean --run tests/runner/lean/KzgComputeChallengeVectors.lean "$output/kzg-compute-challenge-inputs.bin" > "$output/kzg-compute-challenge-reference.log"
python3 -I tests/runner/check_kzg_compute_challenge_vectors.py --build "$build" --reference-input "$output/kzg-compute-challenge-inputs.bin" > "$output/kzg-compute-challenge-direct.log"
run_isa() {
    isa=$1
    shift
    for profile in "$@"; do
        runner="$build/linux-$isa/runner${profile#"$isa"}"
        echo "linux-$profile"
        case "$isa" in
            x86_64) "$runner" "$vectors" kzg-official.bin kzg-generated.bin ;;
            arm64) qemu-aarch64 -cpu max "$runner" "$vectors" kzg-official.bin kzg-generated.bin ;;
            riscv64) qemu-riscv64 "$runner" "$vectors" kzg-official.bin kzg-generated.bin ;;
        esac
    done
}
run_isa x86_64 x86_64 x86_64-sha > "$tmp/x" & x=$!
run_isa arm64 arm64 arm64-sha > "$tmp/a" & a=$!
run_isa riscv64 riscv64 > "$tmp/r" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$tmp/x" "$tmp/a" "$tmp/r" > "$output/kzg-compute-challenge-production.log"
exit "$failed"
