import Proofs.BlsMillerDoubleEqual
import Lean.Util.CollectAxioms
import Proofs.BlsMiller.ARMFPCR
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsMillerDouble.ARM64.bls_miller_double.equal,
    ``Crypto.BlsMillerDouble.X86_64.bls_miller_double.equal,
    ``Crypto.BlsMillerDouble.X86_64.ADX.bls_miller_double.equal,
    ``Crypto.BlsMillerDouble.RISCV64.bls_miller_double.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty && axioms.size == allowed.size do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
  for name in #[``Crypto.BlsMiller.ARM64.scheduledFPCR,
      ``Crypto.BlsMiller.ARM64.FramedSchedule.preservesFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
