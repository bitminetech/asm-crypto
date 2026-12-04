import Proofs.KzgFrNegEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.KzgFrNeg.ARM64.kzg_fr_neg.equal,
    ``Crypto.KzgFrNeg.X86_64.kzg_fr_neg.equal,
    ``Crypto.KzgFrNeg.RISCV64.kzg_fr_neg.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
