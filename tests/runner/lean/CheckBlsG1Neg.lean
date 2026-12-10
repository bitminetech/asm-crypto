import Proofs.BlsG1NegCanonicalEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1Neg.ARM64Actual.bls_g1_neg.equal,
    ``Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.equal,
    ``Crypto.BlsG1Neg.X86Profiles.Baseline.bls_g1_neg.equal,
    ``Crypto.BlsG1Neg.X86Profiles.Accelerated.bls_g1_neg.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsG1Neg.RISCV64Actual.bls_g1_neg.equal
