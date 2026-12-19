import Proofs.BlsPairingCheckEqual
import Lean.Util.CollectAxioms
import Proofs.BlsPairingCheck.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsPairingCheck.ARM64.bls_pairing_check.equal,
    ``Crypto.BlsPairingCheck.X86_64.bls_pairing_check.equal,
    ``Crypto.BlsPairingCheck.X86_64.ADX.bls_pairing_check.equal,
    ``Crypto.BlsPairingCheck.RISCV64.bls_pairing_check.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsPairingCheck.SailClaimAudit.check ``Crypto.BlsPairingCheck.RISCV64.bls_pairing_check.equal
  for name in #[``Crypto.BlsPairingCheck.ARM64.Call.realize,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
