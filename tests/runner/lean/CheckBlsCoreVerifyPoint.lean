import Proofs.BlsCoreVerifyPointEqual
import Lean.Util.CollectAxioms
import Proofs.BlsCoreVerifyPoint.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsCoreVerifyPoint.ARM64.bls_core_verify_point.equal,
    ``Crypto.BlsCoreVerifyPoint.X86_64.bls_core_verify_point.equal,
    ``Crypto.BlsCoreVerifyPoint.X86_64.ADX.bls_core_verify_point.equal,
    ``Crypto.BlsCoreVerifyPoint.RISCV64.bls_core_verify_point.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsCoreVerifyPoint.SailClaimAudit.check ``Crypto.BlsCoreVerifyPoint.RISCV64.bls_core_verify_point.equal
  for name in #[``Crypto.BlsCoreVerifyPoint.ARM64.Stages.Call.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
