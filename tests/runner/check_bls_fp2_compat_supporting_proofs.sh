#!/bin/sh
# Check a single output-first routine against the pinned Lean toolchain.
set -eu
cd "$(dirname "$0")/../.."
op=$1
case "$op" in
    add) stem=Add ;;
    neg) stem=NegLegacy ;;
    sub) stem=Sub ;;
    mul_nr) stem=MulNr ;;
    *) exit 2 ;;
esac
family="bls-fp2-$(echo "$op" | tr _ -)-compat"
module="BlsFp2$stem"
if [ "$op" = neg ]; then
    family=bls-fp2-neg-legacy
    adapter=Proofs.BlsFp2NegStandard.Limbs
else
    adapter="Proofs.${module}Standard.EthLibAdapter"
    module="${module}Compat"
fi
mkdir -p build/verification
log="build/verification/$family"
rm -f "$log-status.json" "build/verification/checked-equal-$family.json"
python3 -I tests/runner/check_lean_dependencies.py > "$log-dependencies.json"
python3 -I tests/runner/generate_bls_fp2_compat_proofs.py --check
python3 -I tests/runner/generate_riscv64_sail_decode.py --image "$family" --output lean \
    --module-prefix Proofs.RISCV64.Generated --check
lake build "+Proofs.${module}Equal:olean" "+${adapter}:olean" +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 "tests/runner/lean/Expected${module}.lean" > "$log-statement.log"
lake env lean --tstack=400000 "tests/runner/lean/Check${module}.lean" > "$log-axioms.log"
if [ "$op" = neg ]; then
    python3 -I tests/runner/check_bls_fp2_neg_legacy_linked_images.py > "$log-artifacts.json"
else
    python3 -I tests/runner/check_bls_fp2_compat_linked_images.py "$op" > "$log-artifacts.json"
fi
python3 -I tests/runner/check_bls_fp2_compat_vectors.py "$op" > "$log-direct.log"
pids=""
for isa in ARM X86 RISCV; do
    target="Proofs.$module.${isa}Equal"
    (lake env leanchecker --fresh "$target" && printf 'leanchecker --fresh %s passed\n' "$target") > "$log-$isa-kernel.log" 2>&1 &
    pids="$pids $!"
done
if [ "$op" = neg ]; then
    target="Proofs.$module.EthLibAdapter"
    (lake env leanchecker --fresh "$target" && printf 'leanchecker --fresh %s passed\n' "$target") > "$log-EthLib-kernel.log" 2>&1 &
    pids="$pids $!"
fi
rc=0
for pid in $pids; do wait "$pid" || rc=1; done
[ "$rc" -eq 0 ] || exit 1
python3 -I tests/runner/hmac_equal.py report "--$family"
