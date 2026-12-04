import Proofs.KzgFrCanonicalEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.FrCanonical.ARM64.kzg_fr_canonical.equal,
    ``Crypto.Kzg.FrCanonical.X86_64.kzg_fr_canonical.equal,
    ``Crypto.Kzg.FrCanonical.RISCV64.kzg_fr_canonical.equal]
  for name in names do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
