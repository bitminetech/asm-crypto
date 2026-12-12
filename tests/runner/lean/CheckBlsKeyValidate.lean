import Proofs.BlsKeyValidateEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.BlsKeyValidate.ARM64.bls_key_validate.equal,
    ``Crypto.BlsKeyValidate.RISCV64.bls_key_validate.equal,
    ``Crypto.BlsKeyValidate.X86_64.bls_key_validate.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.check ``Crypto.BlsKeyValidate.RISCV64.bls_key_validate.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.BlsKeyValidate.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.BlsKeyValidate.ARM64.referenceWithFPCR,
                ``Crypto.BlsKeyValidate.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsKeyValidate.RISCV64.serial
  let axioms ← collectAxioms name
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "Forbidden RV64 serial frame axioms in {name}: {axioms}"
  logInfo m!"SERIAL FRAME PASS {name}: {axioms}"
