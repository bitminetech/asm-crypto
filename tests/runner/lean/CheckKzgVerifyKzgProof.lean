import Proofs.KzgVerifyKzgProofEqual
import Lean.Util.CollectAxioms
import Proofs.KzgVerifyKzgProof.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.VerifyKzgProof.ARM64.kzg_verify_kzg_proof.equal,
    ``Crypto.Kzg.VerifyKzgProof.X86_64.kzg_verify_kzg_proof.equal,
    ``Crypto.Kzg.VerifyKzgProof.X86_64.ADX.kzg_verify_kzg_proof.equal,
    ``Crypto.Kzg.VerifyKzgProof.RISCV64.kzg_verify_kzg_proof.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {toString axioms.toList}"
  Crypto.Kzg.VerifyKzgProof.SailClaimAudit.check ``Crypto.Kzg.VerifyKzgProof.RISCV64.kzg_verify_kzg_proof.equal
  for name in #[``Crypto.Kzg.VerifyKzgProof.ARM64.Stages.Call.realize,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {toString axioms.toList}"
    logInfo m!"FPCR FRAME PASS {name}: {toString axioms.toList}"
