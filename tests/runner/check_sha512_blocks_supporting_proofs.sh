#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/sha512-blocks-status.json" "$output/checked-equal-sha512-blocks.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/sha512-blocks-dependencies.json"
python3 -I tests/runner/test_sha512_blocks_registration.py
lake build +Proofs.SHA512Blocks.AllEqual:olean +Proofs.SailClaimAudit:olean
lake env lean tests/runner/lean/ExpectedSHA512Blocks.lean > "$output/sha512-blocks-typed.log"
python3 -I tests/runner/check_sha512_blocks_linked_images.py > "$output/sha512-blocks-artifacts.json"
lake env lean tests/runner/lean/CheckSHA512Blocks.lean > "$output/sha512-blocks-axioms.log"
python3 -I tests/runner/generate_sha512_block_vectors.py "$output/sha512-blocks.bin"
lake env lean --run tests/runner/lean/SHA512BlocksVectors.lean "$output/sha512-blocks.bin" > "$output/sha512-blocks-reference-vectors.log"
ulimit -s 262144
python3 -I tests/runner/replay_audited_proofs.py Proofs.SHA512Blocks.AllEqual "$output/sha512-blocks-axioms.log" \
  --isa-module ARM64 Proofs.SHA512Blocks.ARM64Equal \
  --isa-module X86_64 Proofs.SHA512Blocks.X86Equal \
  --isa-module RISCV64 Proofs.SHA512Blocks.RISCV64Equal > "$output/sha512-blocks-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --sha512-blocks
