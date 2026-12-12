#!/bin/sh
# Run with pinned Lean, thirteen linked profiles, and the production KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-domain-status.json" "$output/checked-equal-kzg-domain.json"
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-domain-dependencies.json"
python3 -I tests/runner/generate_riscv64_sail_decode.py --image kzg-domain-qualified --output lean --module-prefix Proofs.RISCV64.Generated --check
lake build +Proofs.KzgDomain:olean +Proofs.SailClaimAudit:olean
lake env lean --tstack=400000 tests/runner/lean/ExpectedKzgDomain.lean > "$output/kzg-domain-typed.log"
lake env lean --run tests/runner/lean/KzgDomainExpectedVectors.lean "$output/kzg-domain-montgomery.bin"
( cd "$output" && sha256sum kzg-domain-montgomery.bin ) > "$output/kzg-domain-vectors.log"
python3 -I tests/runner/test_kzg_domain_native.py --expected "$output/kzg-domain-montgomery.bin" --vectors "${1:-vectors}" > "$output/kzg-domain-native.log"
lake env lean tests/runner/lean/CheckKzgDomain.lean > "$output/kzg-domain-axioms.log"
python3 -I tests/runner/check_kzg_domain_linked_images.py > "$output/kzg-domain-artifacts.json"
python3 -I tests/runner/test_kzg_domain_linked_mutations.py > "$output/kzg-domain-mutations.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgDomain "$output/kzg-domain-axioms.log" \
  --isa-module ARM64 Proofs.KzgDomain.Qualified.ARMEqual \
  --isa-module X86_64 Proofs.KzgDomain.Qualified.X86Equal \
  --isa-module RISCV64 Proofs.KzgDomain.Qualified.RISCVEqual \
  --lean-thread-stack-kb 400000 > "$output/kzg-domain-kernel.log" 2>&1
lake env lean tests/runner/lean/CheckKzgDomainBridge.lean > "$output/kzg-domain-bridge-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgDomain.Qualified.EthLib "$output/kzg-domain-bridge-axioms.log" > "$output/kzg-domain-bridge-kernel.log" 2>&1
lake env lean --run tests/runner/lean/ReplayEqual.lean Proofs.KzgDomain.Qualified.ARMEqual \
  Crypto.Kzg.Domain.Qualified.ARM64.Scheduled.framed > "$output/kzg-domain-fpcr-kernel.log" 2>&1
python3 -I tests/runner/hmac_equal.py report --kzg-domain
