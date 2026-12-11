import Proofs.KzgFrNegEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.KzgFrNeg.ARM64.kzg_fr_neg.equal,
    ``Crypto.KzgFrNeg.X86_64.kzg_fr_neg.equal,
    ``Crypto.KzgFrNeg.RISCV64.kzg_fr_neg.equal]
  let supporting := #[``Crypto.KzgFrNeg.reference_modular,
    ``Crypto.KzgFrNeg.result_has_pinned_bytes, ``Crypto.KzgFrNeg.ARM64.referenceWithFPCR]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names ++ supporting do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    if names.contains name then
      logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
