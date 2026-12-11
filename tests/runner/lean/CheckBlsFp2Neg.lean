import Proofs.BlsFp2NegStandardEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2NegStandard.ARM64.bls_fp2_neg.equal,
    ``Crypto.BlsFp2NegStandard.X86_64.bls_fp2_neg.equal,
    ``Crypto.BlsFp2NegStandard.RISCV64.bls_fp2_neg.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
