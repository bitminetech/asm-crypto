import Proofs.BlsG2AffineEqual
import Proofs.BlsG2Affine.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsG2Affine.ARM64.bls_g2_affine.equal,
    ``Crypto.BlsG2Affine.X86_64.bls_g2_affine.equal,
    ``Crypto.BlsG2Affine.RISCV64.bls_g2_affine.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.BlsG2Affine.SailClaimAudit.check names[2]!
