import Proofs.KzgTrustedSetupOfBytesEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.TrustedSetupOfBytes.ARM64.kzg_trusted_setup_of_bytes.equal,
    ``Crypto.Kzg.TrustedSetupOfBytes.X86_64.kzg_trusted_setup_of_bytes.equal,
    ``Crypto.Kzg.TrustedSetupOfBytes.X86_64.ADX.kzg_trusted_setup_of_bytes.equal,
    ``Crypto.Kzg.TrustedSetupOfBytes.RISCV64.kzg_trusted_setup_of_bytes.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.SailClaimAudit.check ``Crypto.Kzg.TrustedSetupOfBytes.RISCV64.kzg_trusted_setup_of_bytes.equal
  for name in #[``Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.Call.realize,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
