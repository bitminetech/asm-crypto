import Proofs.KzgValidateG1Equal
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.KzgValidateG1.ARM64.kzg_validate_g1.equal,
    ``Crypto.KzgValidateG1.RISCV64.kzg_validate_g1.equal,
    ``Crypto.KzgValidateG1.X86_64.kzg_validate_g1.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.KzgValidateG1.RISCV64.kzg_validate_g1.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsKeyValidate.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.KzgValidateG1.ARM64.referenceWithFPCR,
                ``Crypto.KzgValidateG1.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
