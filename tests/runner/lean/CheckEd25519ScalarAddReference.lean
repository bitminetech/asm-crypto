import Reference.Ed25519ScalarAdd
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.Ed25519.ScalarAdd.generic_at_order
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun n => !#[``propext, ``Classical.choice, ``Quot.sound].contains n
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
