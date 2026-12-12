import Proofs.KzgDomain
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.Domain.Qualified.ARM64.kzg_domain.equal,
    ``Crypto.Kzg.Domain.Qualified.X86_64.kzg_domain.equal,
    ``Crypto.Kzg.Domain.Qualified.RISCV64.kzg_domain.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  let frame := ``Crypto.Kzg.Domain.Qualified.ARM64.Scheduled.framed
  let axioms ← collectAxioms frame
  unless (axioms.filter fun n => !allowed.contains n).isEmpty do
    throwError "Forbidden axioms in {frame}: {axioms}"
  logInfo m!"FPCR FRAME PASS {frame}: {axioms}"
