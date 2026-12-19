import Proofs.BlsFastVerifyEqual
import Lean.Util.CollectAxioms
import Proofs.BlsFastVerify.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFastVerify.ARM64.bls_fast_verify.equal,
    ``Crypto.BlsFastVerify.X86_64.bls_fast_verify.equal,
    ``Crypto.BlsFastVerify.X86_64.ADX.bls_fast_verify.equal,
    ``Crypto.BlsFastVerify.RISCV64.bls_fast_verify.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsFastVerify.SailClaimAudit.check ``Crypto.BlsFastVerify.RISCV64.bls_fast_verify.equal
  for name in #[``Crypto.BlsFastVerify.ARM64.Stages.Call.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
