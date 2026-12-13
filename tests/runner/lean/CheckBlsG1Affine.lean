import Proofs.BlsG1AffineEqual
import Proofs.BlsG1Affine.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG1Affine.ARM64.Ambient.bls_g1_affine.equal,
    ``Crypto.BlsG1Affine.X86_64.Baseline.bls_g1_affine.equal,
    ``Crypto.BlsG1Affine.X86_64.Accelerated.bls_g1_affine.equal,
    ``Crypto.BlsG1Affine.RISCV64.Ambient.bls_g1_affine.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsG1Affine.SailClaimAudit.check names[3]!
  let frames := #[
    ``Crypto.BlsG1Affine.ARM64.Ambient.scheduled_fpcr,
    ``Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR]
  for frame in frames do
    let axioms ← collectAxioms frame
    unless axioms.all allowed.contains do
      throwError "Forbidden axioms in {frame}: {axioms}"
    logInfo m!"FPCR FRAME PASS {frame}: {axioms}"
