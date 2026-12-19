#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
lake build +Proofs.ModularAdd:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ModularAddVectors.lean > "$output/modular-add-vectors.log"
lake env lean tests/runner/lean/CheckModularAdd.lean > "$output/modular-add-axioms.log"
lake env lean tests/runner/lean/CheckEd25519ScalarAddReference.lean > "$output/ed25519-scalar-add-reference-axioms.log"
ulimit -s 524288
lake env leanchecker --fresh Proofs.ModularAdd
lake build +Proofs.P256ModPow.Executable:olean +Reference.ModularAdd:olean +Reference.ModularSub:olean
prefix="$output/p256-mod-add"
python3 -I tests/runner/check_secp256k1_mod_pow_vectors.py --curve p256 --operation add \
    --reference-input "$prefix.bin" > "$prefix-direct.log"
lake env lean --tstack=400000 --run tests/runner/lean/P256ModPowRecords.lean add "$prefix.bin" > "$prefix-reference.log"
python3 -I tests/runner/check_p256_mod_pow_trace.py --operation add > "$prefix-trace.log"
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedP256ModAdd.lean
lake env lean --trust=0 --tstack=400000 tests/runner/lean/ExpectedSecp256k1ModAdd.lean
grep -E '^(AXIOMS|SAIL CLAIM) PASS Crypto.Secp256k1.ModAdd\.' "$output/modular-add-axioms.log" > "$output/secp256k1-mod-add-axioms.log"
grep -v 'Crypto.Secp256k1.ModAdd\.' "$output/modular-add-axioms.log" > "$output/modular-add-other-axioms.log"
for item in Secp256k1ModAdd:secp256k1-mod-add ModularAdd:modular-add-other; do
  module=Proofs.${item%:*}
  prefix="$output/${item#*:}"
  python3 -I tests/runner/replay_audited_proofs.py "$module" "$prefix-axioms.log" \
    --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
    --lean-thread-stack-kb 400000 > "$prefix-kernel.log" 2>&1
done
cat "$output/secp256k1-mod-add-kernel.log" "$output/modular-add-other-kernel.log" > "$output/modular-add-kernel.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519ScalarAdd.RFCRecord "$output/ed25519-scalar-add-reference-axioms.log" >> "$output/modular-add-kernel.log" 2>&1
python3 -I tests/runner/test_secp256k1_mod_add_callers.py > "$output/secp256k1-mod-add-mutations.log"
sh tests/runner/check_secp256k1_mod_add_native.sh
grep -E '^(AXIOMS|SAIL CLAIM) PASS Crypto.P256.ModAdd\.' "$output/modular-add-axioms.log" > "$output/p256-mod-add-axioms.log"
module=Proofs.ModularAdd
python3 -I tests/runner/replay_audited_proofs.py "$module" "$output/p256-mod-add-axioms.log" \
  --isa-module ARM64 "$module" --isa-module RISCV64 "$module" --isa-module X86_64 "$module" \
  --lean-thread-stack-kb 400000 > "$output/p256-mod-add-kernel.log" 2>&1
for entry in p256-mod-add:Crypto.P256.ModAdd secp256k1-mod-add:Crypto.Secp256k1.ModAdd ed25519-scalar-add:Crypto.Ed25519.ScalarAdd; do
  family=${entry%%:*}
  namespace=${entry#*:}
  if [ "$family" != secp256k1-mod-add ] && [ "$family" != p256-mod-add ]; then
    grep -F "AXIOMS PASS $namespace." "$output/modular-add-axioms.log" > "$output/$family-axioms.log"
  fi
  python3 -I tests/runner/hmac_equal.py report "--$family"
done
