import Proofs.KzgFk20.ARMFPCR
import Proofs.KzgFk20Equal
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.Kzg.Fk20.ARM64.kzg_fk20.equal,
    ``Crypto.Kzg.Fk20.RISCV64.kzg_fk20.equal,
    ``Crypto.Kzg.Fk20.X86_64.kzg_fk20.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.check ``Crypto.Kzg.Fk20.RISCV64.kzg_fk20.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.Fk20.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.Kzg.Fk20.ARM64.referenceWithFPCR,
                ``Crypto.Kzg.Fk20.ARM64.execution_framed] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
