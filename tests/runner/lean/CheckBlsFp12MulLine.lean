import Proofs.BlsFp12MulLineEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12MulLine.ARM64.bls_fp12_mul_line.equal,
    ``Crypto.BlsFp12MulLine.X86_64.bls_fp12_mul_line.equal,
    ``Crypto.BlsFp12MulLine.RISCV64.bls_fp12_mul_line.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
