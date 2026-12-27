#!/usr/bin/env bash
# Check the three Equal roots and their native and reference evidence.
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")/../.."
stem=KzgVerifyBlobKzgProofBatch
family=kzg-verify-blob-kzg-proof-batch
mkdir -p build/verification
log=build/verification/$family
rm -f "$log-status.json" "build/verification/checked-equal-$family.json"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 -I tests/runner/check_lean_dependencies.py > "$log-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-batch-wrappers \
    --output lean --module-prefix Proofs.RISCV64.Generated --check > "$log-decode.log"
python3 -I tests/runner/check_kzg_batch_linked_images.py --stem "$stem" > "$log-artifacts.json"
python3 -I tests/runner/check_kzg_batch_mutations.py --stem "$stem" > "$log-mutations.log"

# A single Lake graph deduplicates the common dependencies of all three targets.
lake build "+Proofs.${stem}Equal:olean" "+Proofs.$stem.SailClaimAudit:olean" \
    "+Proofs.$stem.Examples:olean" "+Proofs.$stem.ARMPrefix:olean" "+Proofs.$stem.X86Prefix:olean" "+Proofs.$stem.RISCVPrefix:olean"
LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH
lean --tstack=400000 "tests/runner/lean/Expected${stem}Standard.lean" > "$log-statement.log" 2>&1
lean --tstack=400000 "tests/runner/lean/Check${stem}.lean" > "$log-axioms.log" 2>&1
lean -j3 --tstack=400000 --run tests/runner/lean/KzgBatchVectors.lean blob "$tmp/blob.bin" > "$log-oracle.log"
python3 -I tests/runner/check_kzg_batch_vectors.py blob "$tmp/blob.bin" > "$log-direct.log"

replay_equal_root() {
    local target="Proofs.$stem.${1}Equal"
    if [[ -n "${ASM_CRYPTO_PRECOMPUTED_REPLAY_DIR:-}" ]]; then
        local pre="$ASM_CRYPTO_PRECOMPUTED_REPLAY_DIR/$1"
        test -f "$pre/commit" && test "$(cat "$pre/commit")" = "$(git rev-parse HEAD)"
        test -f "$pre/kernel.log" && test "$(cat "$pre/kernel.log")" = "leanchecker --fresh $target passed"
        cp "$pre/kernel.log" "$log-$1-kernel.log"
        return 0
    fi
    (
        ulimit -s 262144 || exit 1
        leanchecker --fresh "$target" || exit 1
        printf 'leanchecker --fresh %s passed\n' "$target"
    ) > "$log-$1-kernel.log" 2>&1
}

# Each root imports the BLS and KZG closures. Bound fresh replay to two processes.
rc=0
available=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
if (( available >= 40 * 1024 * 1024 )); then
    replay_equal_root ARM & left=$!
    replay_equal_root X86 & right=$!
    wait "$left" || rc=1
    wait "$right" || rc=1
else
    replay_equal_root ARM || rc=1
    replay_equal_root X86 || rc=1
fi
replay_equal_root RISCV || rc=1
if ((rc)); then exit "$rc"; fi
python3 -I tests/runner/hmac_equal.py report "--$family"
