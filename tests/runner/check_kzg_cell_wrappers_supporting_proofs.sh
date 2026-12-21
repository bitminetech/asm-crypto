#!/usr/bin/env bash
# Incremental check for the two cell wrappers, including the scheduled child calls.
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")/../.."
audit=tests/runner/lean/CheckKzgCellWrappers.lean
if [[ "${1:-}" != --built ]]; then
    roots=()
    while read -r keyword module _; do
        if [[ "$keyword" == import && "$module" == Proofs.* ]]; then
            roots+=("+$module:olean")
        fi
    done < "$audit"
    lake build "${roots[@]}"
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="${LEAN_PATH:?--built requires a configured Lean build path}"
lean -j3 --tstack=400000 -R tests/runner/lean "$audit"
