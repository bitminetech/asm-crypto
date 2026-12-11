import Proofs.BlsFp2Sgn0Equal
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2Sgn0.ARM64.bls_fp2_sgn0.equal,
    ``Crypto.BlsFp2Sgn0.X86_64.bls_fp2_sgn0.equal,
    ``Crypto.BlsFp2Sgn0.X86_64.ADX.bls_fp2_sgn0.equal,
    ``Crypto.BlsFp2Sgn0.RISCV64.bls_fp2_sgn0.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
