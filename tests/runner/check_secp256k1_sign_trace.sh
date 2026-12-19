#!/bin/sh
# Linux x86-64 with SHA-NI, LLVM 23 and the Unicorn 2.1.4 wheel unpacked
# under build/uc. Set UNICORN_ROOT to use a different wheel location.
set -eu
cd "$(dirname "$0")/../.."
uc=${UNICORN_ROOT:-"$PWD/build/uc/unicorn"}
build=${ASM_CRYPTO_BUILD:-build}
packed="$build/verification/secp256k1"
python3 -I tests/runner/check_secp256k1_sign_vectors.py "${SECP256K1_VECTORS:-vectors}" "$packed"
export LD_LIBRARY_PATH="$uc/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
clang -fuse-ld=lld -O3 -Wall -Wextra -Werror -I"$uc/include" \
    tests/runner/secp256k1_sign_trace.c -L"$uc/lib" -l:libunicorn.so.2 -o "$packed/trace"
trace_isa() {
    python3 -IB tests/runner/check_secp256k1_sign_trace.py "$build" "$packed/trace" "$packed" --isa "$1"
}
trace_isa x86_64 > "$packed/trace-x86_64.log" & x=$!
trace_isa arm64 > "$packed/trace-arm64.log" & a=$!
trace_isa riscv64 > "$packed/trace-riscv64.log" & r=$!
failed=0
for pid in "$x" "$a" "$r"; do wait "$pid" || failed=1; done
cat "$packed/trace-x86_64.log" "$packed/trace-arm64.log" "$packed/trace-riscv64.log"
exit "$failed"
