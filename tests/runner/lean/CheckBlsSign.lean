import Proofs.BlsSignEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsSign.ARM64.bls_sign.equal,
    ``Crypto.BlsSign.X86_64.bls_sign.equal,
    ``Crypto.BlsSign.X86_64.ADX.bls_sign.equal,
    ``Crypto.BlsSign.RISCV64.bls_sign.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  for name in #[``Crypto.BlsSign.ARM64.Stages.Serial.realize,
      ``Crypto.BlsXmd.ARM64.Schedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
