#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
lake build +Proofs.ModularSub:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ModularSubVectors.lean > "$output/modular-sub-vectors.log"
lake env lean tests/runner/lean/CheckModularSub.lean > "$output/modular-sub-axioms.log"
ulimit -s 524288
lake env leanchecker --fresh Proofs.ModularSub
lake build +Proofs.P256ModPow.Executable:olean +Reference.ModularAdd:olean +Reference.ModularSub:olean
prefix="$output/p256-mod-sub"
python3 -I tests/runner/check_secp256k1_mod_pow_vectors.py --curve p256 --operation sub \
    --reference-input "$prefix.bin" > "$prefix-direct.log"
lake env lean --tstack=400000 --run tests/runner/lean/P256ModPowRecords.lean sub "$prefix.bin" > "$prefix-reference.log"
python3 -I tests/runner/check_p256_mod_pow_trace.py --operation sub > "$prefix-trace.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedP256ModSub.lean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1ModSub.lean
grep -E '^(AXIOMS|SAIL CLAIM) PASS Crypto.Secp256k1.ModSub\.' "$output/modular-sub-axioms.log" > "$output/secp256k1-mod-sub-axioms.log"
grep -v 'Crypto.Secp256k1.ModSub\.' "$output/modular-sub-axioms.log" > "$output/modular-sub-other-axioms.log"
for item in Secp256k1ModSub:secp256k1-mod-sub ModularSub:modular-sub-other; do
  module=Proofs.${item%:*}
  prefix="$output/${item#*:}"
  python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
    --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
    --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1
done
cat "$output/secp256k1-mod-sub-kernel.log" "$output/modular-sub-other-kernel.log" > "$output/modular-sub-kernel.log"
python3 -I tests/runner/test_secp256k1_mod_sub_callers.py > "$output/secp256k1-mod-sub-mutations.log"
sh tests/runner/check_secp256k1_mod_sub_native.sh
grep -E '^(AXIOMS|SAIL CLAIM) PASS Crypto.P256.ModSub\.' "$output/modular-sub-axioms.log" > "$output/p256-mod-sub-axioms.log"
module=Proofs.ModularSub
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/p256-mod-sub-axioms.log" \
  --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
  --lean-thread-stack-kb 400000 > "$output/p256-mod-sub-kernel.log" 2>&1
for entry in p256-mod-sub:Crypto.P256.ModSub secp256k1-mod-sub:Crypto.Secp256k1.ModSub; do
  family=${entry%%:*}
  namespace=${entry#*:}
  if [ "$family" != secp256k1-mod-sub ] && [ "$family" != p256-mod-sub ]; then
    grep -F "AXIOMS PASS $namespace." "$output/modular-sub-axioms.log" > "$output/$family-axioms.log"
  fi
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
