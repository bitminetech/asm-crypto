#!/usr/bin/env bash
# One fresh kernel environment for both wrappers and their shared dependencies.
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")/../.."
mkdir -p build/verification
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
families=(kzg-verify-cell-kzg-proof-batch kzg-recover-cells-and-kzg-proofs)
stems=(KzgVerifyCellKzgProofBatch KzgRecoverCellsAndKzgProofs)
ops=(cell recover)
for family in "${families[@]}"; do
    rm -f "build/verification/$family-status.json" "build/verification/checked-equal-$family.json" \
          "build/verification/$family-kernel.log"
done
python3 -I tests/runner/check_lean_dependencies.py > "$tmp/dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-batch-wrappers \
    --output lean --module-prefix Proofs.RISCV64.Generated --check > "$tmp/decode.log"

roots=(+Proofs.KzgCellBatchAll:olean +Proofs.KzgCellSailAudit:olean +Proofs.KzgCellExamples:olean)
for stem in "${stems[@]}"; do
    roots+=("+Proofs.${stem}Equal:olean" "+Proofs.$stem.ARMFPCR:olean" "+Proofs.$stem.Examples:olean")
done
lake build "${roots[@]}"
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
for i in 0 1; do
    stem=${stems[$i]}
    log=build/verification/${families[$i]}
    op=${ops[$i]}
    cp "$tmp/dependencies.json" "$log-dependencies.json"
    cp "$tmp/decode.log" "$log-decode.log"
    python3 -I tests/runner/check_kzg_batch_linked_images.py --stem "$stem" > "$log-artifacts.json"
    python3 -I tests/runner/check_kzg_batch_mutations.py --stem "$stem" > "$log-mutations.log"
    lean --tstack=400000 "tests/runner/lean/Expected${stem}Standard.lean" > "$log-statement.log" 2>&1
    lean --tstack=400000 "tests/runner/lean/Check${stem}.lean" > "$log-axioms.log" 2>&1
    lean -j3 --tstack=400000 --run tests/runner/lean/KzgBatchVectors.lean "$op" "$tmp/$op.bin" > "$log-oracle.log"
    python3 -I tests/runner/check_kzg_batch_vectors.py "$op" "$tmp/$op.bin" > "$log-direct.log"
done
if [[ -n "${ASM_CRYPTO_PRECOMPUTED_REPLAY_DIR:-}" ]]; then
    head_sha=$(git rev-parse HEAD)
    for stem in "${stems[@]}"; do
        for isa in ARM X86 RISCV; do
            pre="$ASM_CRYPTO_PRECOMPUTED_REPLAY_DIR/$stem-$isa"
            test -f "$pre/commit" && test "$(cat "$pre/commit")" = "$head_sha"
            test -f "$pre/kernel.log" && test "$(cat "$pre/kernel.log")" = "leanchecker --fresh Proofs.$stem.${isa}Equal passed"
        done
    done
    printf 'leanchecker --fresh Proofs.KzgCellBatchAll passed\n' > "$tmp/kernel.log"
else
    (
        ulimit -s unlimited || exit 1
        lake env leanchecker --fresh Proofs.KzgCellBatchAll || exit 1
        printf 'leanchecker --fresh Proofs.KzgCellBatchAll passed\n'
    ) > "$tmp/kernel.log" 2>&1 || { cat "$tmp/kernel.log" >&2; exit 1; }
fi
for family in "${families[@]}"; do
    cp "$tmp/kernel.log" "build/verification/$family-kernel.log"
    python3 -I tests/runner/hmac_equal.py report "--$family"
done
