import Proofs.BlsFp12CyclotomicSquareEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp12CyclotomicSquare.ARM64.bls_fp12_cyclotomic_square.equal,
    ``Crypto.BlsFp12CyclotomicSquare.X86_64.bls_fp12_cyclotomic_square.equal,
    ``Crypto.BlsFp12CyclotomicSquare.RISCV64.bls_fp12_cyclotomic_square.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
