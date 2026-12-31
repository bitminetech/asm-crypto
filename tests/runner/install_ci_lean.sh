#!/usr/bin/env bash
# Free ~45 GiB of unused preinstalled runner SDKs & Docker images, configure 16G zstd zram,
# and resize /swapfile2 to 16G (or /mnt/swapfile2 if /mnt is mounted) so / has ~98 GiB free for 54 GiB .olean archives.
set -euo pipefail
sudo docker image prune -af >/dev/null 2>&1 || true
sudo rm -rf /usr/local/lib/android /usr/share/dotnet /opt/ghc /usr/local/share/boost \
  /opt/hostedtoolcache /usr/share/swift /usr/local/lib/node_modules /opt/az /usr/lib/jvm \
  /usr/local/aws-cli /usr/local/aws-sam-cli /usr/local/julia* /usr/share/sbt \
  /usr/local/sqlpackage /opt/google /opt/microsoft /opt/pipx || true
if sudo modprobe zram 2>/dev/null && [ -e /sys/block/zram0/disksize ] && ! swapon --show=NAME --noheadings | grep -qx /dev/zram0; then
  echo zstd | sudo tee /sys/block/zram0/comp_algorithm >/dev/null || true
  echo 16G | sudo tee /sys/block/zram0/disksize >/dev/null && sudo mkswap /dev/zram0 >/dev/null && sudo swapon -p 100 /dev/zram0 || true
  sudo sysctl -qw vm.page-cluster=0 vm.swappiness=100 || true
fi
if mountpoint -q /mnt && [ "$(df -BG --output=avail /mnt | tail -1 | tr -dc '0-9')" -ge 36 ]; then
  if ! swapon --show=NAME --noheadings | grep -qx /mnt/swapfile2; then
    sudo rm -f /mnt/swapfile2
    sudo fallocate -l 32G /mnt/swapfile2
    sudo chmod 600 /mnt/swapfile2
    sudo mkswap /mnt/swapfile2 >/dev/null
    sudo swapon -p 20 /mnt/swapfile2
  fi
  if swapon --show=NAME --noheadings | grep -qx /swapfile2; then
    sudo swapoff /swapfile2 || true
  fi
  sudo rm -f /swapfile2
else
  # Replace any 36G/48G /swapfile2 on / with 16G /swapfile2 (16G RAM + 16G zstd zram + 16G swapfile = 48G VM, leaving ~98 GiB free on /).
  cur_swap_bytes=0
  if [ -f /swapfile2 ]; then
    cur_swap_bytes=$(stat -c %s /swapfile2 2>/dev/null || echo 0)
  fi
  if [ "$cur_swap_bytes" -gt 18000000000 ] || ! swapon --show=NAME --noheadings | grep -qx /swapfile2; then
    if swapon --show=NAME --noheadings | grep -qx /swapfile2; then
      sudo swapoff /swapfile2 || true
    fi
    sudo rm -f /swapfile2
    sudo fallocate -l 16G /swapfile2
    sudo chmod 600 /swapfile2
    sudo mkswap /swapfile2 >/dev/null
    sudo swapon -p 10 /swapfile2
  fi
fi
free -h
df -h /

# Release downloads can return a transient 403 during the proof matrix.
curl -fsSL --retry 5 --retry-all-errors --retry-delay 15 -o "$RUNNER_TEMP/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.29.1/lean-4.29.1-linux.tar.zst
echo "bf062d29556d655685fb287563c249ad6a8fde34352c18b5e32568a595c1aec1  $RUNNER_TEMP/lean.tar.zst" | sha256sum -c -
mkdir -p "$RUNNER_TEMP/lean"
tar --zstd -xf "$RUNNER_TEMP/lean.tar.zst" -C "$RUNNER_TEMP/lean" --strip-components=1
mv "$RUNNER_TEMP/lean/bin/leanchecker" "$RUNNER_TEMP/lean/bin/leanchecker.real"
printf '#!/usr/bin/env bash\nulimit -s unlimited 2>/dev/null || ulimit -s 524288 2>/dev/null || true\nexec "$(dirname "$0")/leanchecker.real" "$@"\n' > "$RUNNER_TEMP/lean/bin/leanchecker"
chmod +x "$RUNNER_TEMP/lean/bin/leanchecker"
echo "$RUNNER_TEMP/lean/bin" >> "$GITHUB_PATH"
rm "$RUNNER_TEMP/lean.tar.zst"
