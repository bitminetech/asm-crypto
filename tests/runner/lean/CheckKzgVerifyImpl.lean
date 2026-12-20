import Proofs.KzgVerifyImplEqual
import Lean.Util.CollectAxioms
import Proofs.KzgVerifyImpl.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyImpl.ARM64.kzg_verify_impl.equal,
    ``Crypto.Kzg.VerifyImpl.X86_64.kzg_verify_impl.equal,
    ``Crypto.Kzg.VerifyImpl.X86_64.ADX.kzg_verify_impl.equal,
    ``Crypto.Kzg.VerifyImpl.RISCV64.kzg_verify_impl.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.Kzg.VerifyImpl.SailClaimAudit.check ``Crypto.Kzg.VerifyImpl.RISCV64.kzg_verify_impl.equal
  for name in #[``Crypto.Kzg.VerifyImpl.ARM64.Stages.Call.realize,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
