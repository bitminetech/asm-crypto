#!/usr/bin/env bash
# Only Ubuntu packages are needed. Unrelated third-party feeds on hosted
# runners can fail independently and prevent installation of the cross headers.
set -euo pipefail
apt=(sudo apt-get -o Acquire::Retries=3)
if [[ -s /etc/apt/sources.list.d/ubuntu.sources ]]; then
  apt+=(-o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-)
fi
"${apt[@]}" update
"${apt[@]}" install -y clang-18 llvm-18 lld-18 qemu-user python3-pip unzip \
  gcc-aarch64-linux-gnu gcc-riscv64-linux-gnu libc6-dev-arm64-cross libc6-dev-riscv64-cross
if [[ -d build ]]; then
  chmod +x build/linux-x86_64/runner{,-sha} build/linux-arm64/runner{,-sha} build/linux-riscv64/runner 2>/dev/null || true
  if [[ ! -d build/uc/unicorn ]]; then
    python3 -m pip download --no-deps --only-binary=:all: -d "${RUNNER_TEMP:-/tmp}/ucwhl" unicorn==2.1.4
    mkdir -p build/uc
    unzip -q -o "${RUNNER_TEMP:-/tmp}/ucwhl"/unicorn-2.1.4-*.whl -d build/uc
  fi
fi
if [[ -n "${GITHUB_PATH:-}" ]]; then
  echo /usr/lib/llvm-18/bin >> "$GITHUB_PATH"
fi
