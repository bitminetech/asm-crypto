import Proofs.BlsVerifyEqual
import Lean.Util.CollectAxioms
import Proofs.BlsVerify.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsVerify.ARM64.bls_verify.equal,
    ``Crypto.BlsVerify.X86_64.bls_verify.equal,
    ``Crypto.BlsVerify.X86_64.ADX.bls_verify.equal,
    ``Crypto.BlsVerify.RISCV64.bls_verify.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsVerify.SailClaimAudit.check ``Crypto.BlsVerify.RISCV64.bls_verify.equal
  for name in #[``Crypto.BlsVerify.ARM64.Stages.Call.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
