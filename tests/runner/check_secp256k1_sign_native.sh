#!/bin/sh
# Run the packed secp256k1 ABI cases against the Linux archives.
set -eu
cd "$(dirname "$0")/../.."
build=${ASM_CRYPTO_BUILD:-build}
packed="$build/verification/secp256k1"
python3 -I tests/runner/check_secp256k1_sign_vectors.py "${SECP256K1_VECTORS:-vectors}" "$packed"
run_isa() {
    isa=$1
    case "$isa" in
        x86_64) target=x86_64-linux-gnu; arch=-march=x86-64; sign=1992; verify=1816; set -- ;;
        arm64) target=aarch64-linux-gnu; arch=-march=armv8-a; sign=2032; verify=1856; set -- qemu-aarch64 -cpu max ;;
        riscv64) target=riscv64-linux-gnu; arch="-march=rv64gc -mabi=lp64d"; sign=2112; verify=1936; set -- qemu-riscv64 ;;
    esac
    clang --target="$target" $arch -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
        tests/runner/secp256k1_sign_retry.c "$build/linux-$isa/libasm-crypto.a" \
        -o "$packed/$isa-retry" || return 1
    "$@" "$packed/$isa-retry" || return 1
    for suffix in '' -sha; do
        if [ "$isa$suffix" = riscv64-sha ]; then continue; fi
        exe="$packed/$isa$suffix"
        clang --target="$target" $arch -std=c11 -O2 -Wall -Wextra -Werror -static -fuse-ld=lld \
            -DSIGN_STACK="$sign" -DVERIFY_STACK="$verify" -Iplatform/linux \
            tests/runner/secp256k1_sign_vectors.c "tests/runner/abi_$isa.s" \
            "$build/linux-$isa/libasm-crypto$suffix.a" -o "$exe" || return 1
        echo "linux-$isa$suffix"
        "$@" "$exe" "$packed/sign.bin" "$packed/verify.bin" || return 1
    done
}
run_isa x86_64 > "$packed/native-x86_64.log" & x=$!
run_isa arm64 > "$packed/native-arm64.log" & a=$!
run_isa riscv64 > "$packed/native-riscv64.log" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$packed/native-x86_64.log" "$packed/native-arm64.log" "$packed/native-riscv64.log"
exit "$failed"
