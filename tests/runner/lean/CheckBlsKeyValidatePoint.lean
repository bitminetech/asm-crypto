import Proofs.BlsKeyValidatePointEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsKeyValidatePoint.ARM64.bls_key_validate_point.equal,
    ``Crypto.BlsKeyValidatePoint.RISCV64.bls_key_validate_point.equal,
    ``Crypto.BlsKeyValidatePoint.X86_64.bls_key_validate_point.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsKeyValidatePoint.RISCV64.bls_key_validate_point.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsKeyValidatePoint.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.BlsKeyValidatePoint.ARM64.referenceWithFPCR,
                ``Crypto.BlsKeyValidatePoint.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
