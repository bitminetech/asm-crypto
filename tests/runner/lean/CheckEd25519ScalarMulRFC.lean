import Reference.Ed25519ScalarMulRFC
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let names := #[``Crypto.Ed25519.ScalarMul.generic_at_order,
    ``Crypto.Ed25519.ScalarMul.rfcMontgomery_value,
    ``Crypto.Ed25519.ScalarMul.rfcMontgomery_reduced,
    ``Crypto.Ed25519.ScalarAdd.caller_record_is_order]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
