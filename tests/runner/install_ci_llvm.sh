#!/usr/bin/env bash
set -euo pipefail
if ! command -v llvm-nm >/dev/null || ! command -v llvm-objdump >/dev/null || ! command -v ld64.lld >/dev/null || ! command -v ld.lld >/dev/null || ! command -v lld-link >/dev/null || ! command -v qemu-aarch64 >/dev/null || ! command -v qemu-riscv64 >/dev/null; then
  apt=(sudo apt-get -o Acquire::Retries=3)
  if [[ -s /etc/apt/sources.list.d/ubuntu.sources ]]; then
    apt+=(-o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-)
  fi
  "${apt[@]}" update
  "${apt[@]}" install -y llvm-18 lld-18 qemu-user
fi
if [[ -n "${GITHUB_PATH:-}" ]]; then
  echo /usr/lib/llvm-18/bin >> "$GITHUB_PATH"
fi
