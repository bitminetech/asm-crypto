#!/bin/sh
# Run with the pinned Lean toolchain and all three Linux runners.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/hmac-sha256-status.json" "$output/checked-equal-hmac-sha256.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/hmac-sha256-dependencies.json"
lake build +Proofs.HMACSHA256:olean +Proofs.SailClaimAudit:olean \
  +Proofs.HMACSHA256.ARM64KeyFPCR:olean +Proofs.HMACSHA256.ARM64AcceleratedKeyCall:olean \
  +Proofs.HMACSHA256.X86AcceleratedKeyCall:olean \
  +Proofs.HMACSHA256.ARM64AcceleratedKeyLong:olean +Proofs.HMACSHA256.ARM64AcceleratedKeyShort:olean \
  +Proofs.HMACSHA256.ARM64AcceleratedKeyEqual:olean +Proofs.HMACSHA256.X86AcceleratedKeyEqual:olean \
  +Proofs.HMACSHA256.RISCV64KeyEqual:olean
lake env lean tests/runner/lean/CheckHmacSHA256.lean > "$output/hmac-sha256-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.HMACSHA256 "$output/hmac-sha256-axioms.log" > "$output/hmac-sha256-kernel.log" 2>&1
{
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64KeyFPCR \
    Crypto.HMACSHA256.ARM64.hmac_key.framed
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64AcceleratedKeyCall \
    Crypto.HMACSHA256.ARM64.accelerated_key_after_clear \
    Crypto.HMACSHA256.ARM64.accelerated_key_paired_after_clear
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.X86AcceleratedKeyCall \
    Crypto.HMACSHA256.X86_64.accelerated_key_after_clear \
    Crypto.HMACSHA256.X86_64.accelerated_key_paired_after_clear
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64AcceleratedKeyLong \
    Crypto.HMACSHA256.ARM64.accelerated_key_long_first_return
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64AcceleratedKeyShort \
    Crypto.HMACSHA256.ARM64.accelerated_key_short_first_return
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64AcceleratedKeySchedule \
    Crypto.HMACSHA256.ARM64.accelerated_key_paired_first_return
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.ARM64AcceleratedKeyEqual \
    Crypto.HMACSHA256.ARM64.hmac_key.accelerated_equal
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.X86AcceleratedKeyEqual \
    Crypto.HMACSHA256.X86_64.hmac_key.accelerated_equal
  lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.HMACSHA256.RISCV64KeyEqual \
    Crypto.HMACSHA256.RISCV64.hmac_key.narrow_equal
} > "$output/hmac-key-supporting-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report
