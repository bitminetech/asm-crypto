#!/bin/sh
# Check the decoder's reference, instruction decoding and linked artifacts.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
lake build +Proofs.Ed25519PointDecode.Supporting:olean
python3 tests/runner/generate_riscv64_sail_decode.py --output lean --module-prefix Proofs.RISCV64.Generated \
  --image ed25519-point-decode --check
lake env lean --tstack=400000 tests/runner/lean/CheckEd25519PointDecodeSupporting.lean \
  > "$output/ed25519-point-decode-supporting-axioms.log"
python3 -B tests/runner/test_ed25519_point_decode_reference.py
python3 -I tests/runner/check_ed25519_point_decode_linked_images.py \
  > "$output/ed25519-point-decode-artifacts.json"
python3 -I tests/runner/replay_audited_proofs.py Proofs.Ed25519PointDecode.Supporting \
  "$output/ed25519-point-decode-supporting-axioms.log" --lean-thread-stack-kb 400000 \
  > "$output/ed25519-point-decode-supporting-kernel.log" 2>&1
