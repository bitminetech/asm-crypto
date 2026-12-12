#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
: "${ED25519_SIGN_EXPECTED_MANIFEST:?provide the independently selected signer manifest path}"
: "${ED25519_SIGN_EXPECTED_MANIFEST_SHA256:?provide the independently selected signer manifest digest}"
: "${ED25519_SIGN_EXPECTED:?provide the independently selected typed statement}"
: "${ED25519_SIGN_PRODUCTION_VECTORS:?provide RFC, Wycheproof and generated vector files}"
export SOURCE_DATE_EPOCH=0
ulimit -s 262144
out=build/verification
mkdir -p "$out"
rm -f "$out/checked-equal-ed25519-sign.json"
evidence() {
    python3 -I tests/runner/ed25519_sign_evidence.py "$1" \
        --pin "$ED25519_SIGN_EXPECTED_MANIFEST" --sha256 "$ED25519_SIGN_EXPECTED_MANIFEST_SHA256" \
        --expected "$ED25519_SIGN_EXPECTED"
}
evidence verify
python3 -I tests/runner/check_lean_dependencies.py > "$out/ed25519-sign-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.Ed25519Sign.Generated \
    --image ed25519-sign-entry --check > "$out/ed25519-sign-sail-decode.log"
lake build +Proofs.Ed25519Sign:olean +Proofs.SailClaimAudit:olean > "$out/ed25519-sign-build.log"
lake env lean --tstack=400000 "$ED25519_SIGN_EXPECTED" > "$out/ed25519-sign-typed.log"
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519Sign.lean > "$out/ed25519-sign-axioms.log"
for isa in arm64 x86 riscv64; do
    case "$isa" in
        arm64) suite=ARM64 ;;
        x86) suite=X86 ;;
        riscv64) suite=RISCV64 ;;
    esac
    case "$isa" in
        arm64) model="$out/ed25519-sign-arm64-linked-expected.json" ;;
        *) model="$out/ed25519-sign-$isa-linked.source.json" ;;
    esac
    lake env lean --tstack=400000 --run "tests/runner/lean/Ed25519Sign${suite}Linked.lean" > "$model"
done
python3 -I tests/runner/check_ed25519_sign_entry_image.py \
    --arm64-linked "$out/ed25519-sign-arm64-linked-expected.json" \
    --x86-linked "$out/ed25519-sign-x86-linked.source.json" \
    --riscv64-linked "$out/ed25519-sign-riscv64-linked.source.json" > "$out/ed25519-sign-linked.all.json"
python3 -I tests/runner/test_ed25519_sign_entry_image.py > "$out/ed25519-sign-mutations.log" 2>&1
sh tests/runner/check_ed25519_sign_native.sh > "$out/ed25519-sign-production.log"
lake env lean --tstack=400000 --run tests/runner/lean/Ed25519SignVectors.lean \
    "$ED25519_SIGN_PRODUCTION_VECTORS/ed25519-rfc8032.bin" \
    "$ED25519_SIGN_PRODUCTION_VECTORS/ed25519-generated.bin" > "$out/ed25519-sign-reference-vectors.log"
replay() {
    isa=$1
    module=$2
    shift 2
    lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean "Proofs.Ed25519Sign.$module" \
        "Crypto.Ed25519.Sign.$isa.ed25519_sign.equal" "$@" > "$out/ed25519-sign-kernel-$isa.log" 2>&1
}
replay ARM64 ARM64Equal &
arm=$!
replay X86_64 X86Qualified &
x86=$!
replay RISCV64 RISCV64Qualified Crypto.Ed25519.Sign.signature_composition \
    Crypto.Ed25519.Sign.multiply Crypto.Ed25519.Sign.point_encoding &
rv=$!
failed=0
for replay_pid in "$arm" "$x86" "$rv"; do
    wait "$replay_pid" || failed=1
done
test "$failed" -eq 0
evidence report > "$out/checked-equal-ed25519-sign.pending.json"
mv "$out/checked-equal-ed25519-sign.pending.json" "$out/checked-equal-ed25519-sign.json"
