#!/usr/bin/env bash
# Run from a checkout with the platform archives and linked runners built.
# These checks cover partial results only. They do not issue any equal receipt.
set -euo pipefail
# Provide sufficient kernel stack for replay of the imported instruction models.
ulimit -s 262144
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

if [[ "${1:-}" != "--built" ]]; then
    lake build +Proofs.KzgBatchImages.{ARM,X86,RISCV}{ShortReturn,Lengths}:olean \
               +Reference.BlsFp6MulEthLib:olean \
               +Proofs.KzgVerifyBlobKzgProofBatch.Result:olean \
               +Proofs.KzgVerifyCellKzgProofBatch.Pairing:olean \
               +Proofs.KzgRecoverCellsAndKzgProofs.{ARMRange,X86Range,RISCVRange,Result}:olean
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$tmp:${LEAN_PATH:?--built requires a configured Lean build path}"
pids=()
for isa in ARM X86 RISCV Shared; do
    (
        module="CheckKzgBatch$isa"
        lean -j2 --tstack=400000 -R tests/runner/lean -o "$tmp/$module.olean" "tests/runner/lean/$module.lean"
        leanchecker --fresh "$module"
    ) &
    pids+=("$!")
done
for op in blob cell recover; do
    (
        lean -j3 --tstack=400000 --run tests/runner/lean/KzgBatchVectors.lean "$op" "$tmp/$op.bin"
        python3 -I tests/runner/check_kzg_batch_vectors.py "$op" "$tmp/$op.bin"
    ) &
    pids+=("$!")
done
python3 -I tests/runner/check_kzg_batch_linked_images.py > "$tmp/images.json" &
pids+=("$!")
python3 -I tests/runner/check_kzg_batch_mutations.py &
pids+=("$!")
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-batch-wrappers \
    --output lean --module-prefix Proofs.RISCV64.Generated --check &
pids+=("$!")
rc=0
for pid in "${pids[@]}"; do
    wait "$pid" || rc=1
done
exit "$rc"
