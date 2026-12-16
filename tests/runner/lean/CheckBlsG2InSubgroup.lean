import Proofs.BlsG2InSubgroupEqual
import Lean.Util.CollectAxioms
import Proofs.KzgFrPow.ARMFPCR
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG2InSubgroup.ARM64.bls_g2_in_subgroup.equal,
    ``Crypto.BlsG2InSubgroup.X86_64.bls_g2_in_subgroup.equal,
    ``Crypto.BlsG2InSubgroup.X86_64.ADX.bls_g2_in_subgroup.equal,
    ``Crypto.BlsG2InSubgroup.RISCV64.bls_g2_in_subgroup.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  for name in #[``Crypto.BlsG2InSubgroup.ARM64.scheduled_fpcr,
      ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
