import Proofs.BlsAggregateEqual
import Lean.Util.CollectAxioms
import Proofs.BlsAggregate.ARMFPCR
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsAggregate.ARM64.bls_aggregate.equal,
    ``Crypto.BlsAggregate.X86_64.bls_aggregate.equal,
    ``Crypto.BlsAggregate.X86_64.ADX.bls_aggregate.equal,
    ``Crypto.BlsAggregate.RISCV64.bls_aggregate.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  for name in #[``Crypto.BlsAggregate.ARM64.referenceWithFPCR,
      ``Crypto.BlsAggregate.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
