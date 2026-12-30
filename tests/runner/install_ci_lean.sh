#!/usr/bin/env bash
# Free unused preinstalled runner SDKs so 48G swap + Lake builds never exhaust /.
set -euo pipefail
sudo rm -rf /usr/local/lib/android /usr/share/dotnet /opt/ghc /usr/local/share/boost /opt/hostedtoolcache/CodeQL || true
if sudo modprobe zram 2>/dev/null && [ -e /sys/block/zram0/disksize ] && ! swapon --show=NAME --noheadings | grep -qx /dev/zram0; then
  echo zstd | sudo tee /sys/block/zram0/comp_algorithm >/dev/null || true
  echo 16G | sudo tee /sys/block/zram0/disksize >/dev/null && sudo mkswap /dev/zram0 >/dev/null && sudo swapon -p 100 /dev/zram0 || true
  sudo sysctl -qw vm.page-cluster=0 vm.swappiness=100 || true
fi
if ! swapon --show=NAME --noheadings | grep -qx /swapfile2; then
  sudo rm -f /swapfile2
  sudo fallocate -l 48G /swapfile2
  sudo chmod 600 /swapfile2
  sudo mkswap /swapfile2
  sudo swapon -p 10 /swapfile2
fi
free -h
df -h /

# Release downloads can return a transient 403 during the proof matrix.
curl -fsSL --retry 5 --retry-all-errors --retry-delay 15 -o "$RUNNER_TEMP/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.29.1/lean-4.29.1-linux.tar.zst
echo "bf062d29556d655685fb287563c249ad6a8fde34352c18b5e32568a595c1aec1  $RUNNER_TEMP/lean.tar.zst" | sha256sum -c -
mkdir -p "$RUNNER_TEMP/lean"
tar --zstd -xf "$RUNNER_TEMP/lean.tar.zst" -C "$RUNNER_TEMP/lean" --strip-components=1
echo "$RUNNER_TEMP/lean/bin" >> "$GITHUB_PATH"
rm "$RUNNER_TEMP/lean.tar.zst"
