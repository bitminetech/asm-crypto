import Proofs.KzgBatchInverse.ARMFPCR
import Proofs.KzgBatchInverseEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.Kzg.BatchInverse.ARM64.kzg_batch_inverse.equal,
    ``Crypto.Kzg.BatchInverse.RISCV64.kzg_batch_inverse.equal,
    ``Crypto.Kzg.BatchInverse.X86_64.kzg_batch_inverse.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.check ``Crypto.Kzg.BatchInverse.RISCV64.kzg_batch_inverse.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.BatchInverse.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.Kzg.BatchInverse.ARM64.referenceWithFPCR,
                ``Crypto.Kzg.BatchInverse.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
