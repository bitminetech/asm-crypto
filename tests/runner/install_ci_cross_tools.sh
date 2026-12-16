#!/usr/bin/env bash
# Only Ubuntu packages are needed. Unrelated third-party feeds on hosted
# runners can fail independently and prevent installation of the cross headers.
set -euo pipefail
apt=(sudo apt-get -o Acquire::Retries=3)
if [[ -s /etc/apt/sources.list.d/ubuntu.sources ]]; then
  apt+=(-o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-)
fi
"${apt[@]}" update
"${apt[@]}" install -y clang-18 llvm-18 lld-18 qemu-user \
  gcc-aarch64-linux-gnu gcc-riscv64-linux-gnu libc6-dev-arm64-cross libc6-dev-riscv64-cross
