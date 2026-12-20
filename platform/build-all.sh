#!/bin/sh
# Build the library for all 7 supported targets, and the test runners for
# Linux and Windows, into build/<os>-<isa>/. Link the ARM64 proof probes
# and check every library against the declared interface and frame rules.
# Runs inside the image from platform/linux/Dockerfile, from the repo root.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
for isa in x86_64 arm64 riscv64; do platform/linux/build.sh $isa build/linux-$isa; done
for isa in x86_64 arm64; do
    platform/windows/build.sh $isa build/windows-$isa
    platform/macos/build.sh $isa build/macos-$isa
done
# Link the scalar ARM64 proof probes directly from each library. The loader
# entry selects crypto_sha256 without a C runtime or a second implementation.
ld.lld -m aarch64elf -e crypto_sha256 -u crypto_sha256 \
    -o build/linux-arm64/sha256-linked build/linux-arm64/libasm-crypto.a
lld-link /machine:arm64 /entry:crypto_sha256 /subsystem:console /nodefaultlib /timestamp:0 \
    /out:build/windows-arm64/sha256-linked build/windows-arm64/libasm-crypto.a
ld64.lld -arch arm64 -platform_version macos 11.0 11.0 -e _crypto_sha256 -u _crypto_sha256 \
    -o build/macos-arm64/sha256-linked build/macos-arm64/libasm-crypto.a
python3 -I platform/check.py
python3 -I tests/runner/check_bls_fp2_compat_addresses.py
