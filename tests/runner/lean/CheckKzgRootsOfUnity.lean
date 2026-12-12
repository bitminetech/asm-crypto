import Proofs.KzgRootsOfUnity
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.RootsOfUnity.Qualified.ARM64.kzg_roots_of_unity.equal,
    ``Crypto.Kzg.RootsOfUnity.Qualified.X86_64.kzg_roots_of_unity.equal,
    ``Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.kzg_roots_of_unity.equal]
  for name in names do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.Kzg.RootsOfUnity.Qualified.ARM64.reference_with_fpcr] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
