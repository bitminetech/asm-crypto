#!/bin/sh
# Run with pinned Lean and LLVM, all thirteen linked profiles and the KZG vectors.
set -eu
cd "$(dirname "$0")/../.."
output=build/verification
mkdir -p "$output"
rm -f "$output/kzg-quotient-in-domain-status.json" "$output/checked-equal-kzg-quotient-in-domain.json"
ulimit -s 524288
python3 -I tests/runner/check_lean_dependencies.py > "$output/kzg-quotient-in-domain-dependencies.json"
lake build +Proofs.KzgQuotientInDomainEqual:olean +Proofs.SailClaimAudit:olean +Proofs.KzgQuotientInDomain.ARMFPCR:olean
lake env lean --tstack=400000 --trust=0 tests/runner/lean/ExpectedKzgQuotientInDomain.lean > "$output/kzg-quotient-in-domain-statement.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/KzgQuotientInDomainVectors.lean > "$output/kzg-quotient-in-domain-vectors.log"
lake env lean --tstack=400000 --trust=0 tests/runner/lean/CheckKzgQuotientInDomain.lean > "$output/kzg-quotient-in-domain-axioms.log"
python3 -I tests/runner/replay_audited_proofs.py Proofs.KzgQuotientInDomainEqual "$output/kzg-quotient-in-domain-axioms.log" \
  --lean-thread-stack-kb 400000 \
  --isa-module ARM64 Proofs.KzgQuotientInDomain.ARMEqual \
  --isa-module RISCV64 Proofs.KzgQuotientInDomain.RISCVEqual \
  --isa-module X86_64 Proofs.KzgQuotientInDomain.X86Equal > "$output/kzg-quotient-in-domain-kernel.log" 2>&1
lake env lean --tstack=400000 --run tests/runner/lean/ReplayEqual.lean Proofs.KzgQuotientInDomain.ARMFPCR \
  Crypto.Kzg.QuotientInDomain.ARM64.FramedSchedule.preservesFPCR Crypto.Kzg.QuotientInDomain.ARM64.referenceWithFPCR Crypto.Kzg.QuotientInDomain.ARM64.pairedWithFPCR > "$output/kzg-quotient-in-domain-fpcr-kernel.log" 2>&1
python3 -I tests/runner/check_kzg_quotient_in_domain_linked_images.py > "$output/kzg-quotient-in-domain-artifacts.json"
python3 -I tests/runner/test_kzg_quotient_in_domain_linked_mutations.py > "$output/kzg-quotient-in-domain-mutations.log"
tests/runner/check_kzg_quotient_in_domain_native.sh
python3 -I tests/runner/hmac_equal.py report --kzg-quotient-in-domain
