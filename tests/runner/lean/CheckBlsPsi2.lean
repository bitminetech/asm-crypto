import Proofs.BlsPsi2Equal
import Proofs.BlsPsi2.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsPsi2.ARM64.bls_psi2.equal,
    ``Crypto.BlsPsi2.X86_64.bls_psi2.equal,
    ``Crypto.BlsPsi2.X86_64.ADX.bls_psi2.equal,
    ``Crypto.BlsPsi2.RISCV64.bls_psi2.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  let frames := #[``Crypto.BlsPsi2.ARM64.scheduled_fpcr,
    ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR]
  for name in frames do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
  Crypto.BlsPsi2.SailClaimAudit.check names[3]!
