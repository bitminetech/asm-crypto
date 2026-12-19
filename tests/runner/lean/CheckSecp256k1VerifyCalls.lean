import Proofs.Secp256k1Verify.Check
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Verify.calls_eq_reference,
    ``Crypto.Secp256k1.Verify.inverse_cast,
    ``Crypto.Secp256k1.Verify.quotient_eq,
    ``Crypto.Secp256k1.Verify.zero_coord,
    ``Crypto.Secp256k1.Verify.opposite,
    ``Crypto.Secp256k1.Verify.sum_coord,
    ``Crypto.Secp256k1.Verify.doubleProduct_eq,
    ``Crypto.Secp256k1.Verify.check_eq,
    ``Crypto.Secp256k1.Verify.calls_of_combine]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
