import Proofs.BlsCoreVerifyEqual
import Lean.Util.CollectAxioms
import Proofs.BlsCoreVerify.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsCoreVerify.ARM64.bls_core_verify.equal,
    ``Crypto.BlsCoreVerify.X86_64.bls_core_verify.equal,
    ``Crypto.BlsCoreVerify.X86_64.ADX.bls_core_verify.equal,
    ``Crypto.BlsCoreVerify.RISCV64.bls_core_verify.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsCoreVerify.SailClaimAudit.check ``Crypto.BlsCoreVerify.RISCV64.bls_core_verify.equal
  for name in #[``Crypto.BlsCoreVerify.ARM64.Stages.Call.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
