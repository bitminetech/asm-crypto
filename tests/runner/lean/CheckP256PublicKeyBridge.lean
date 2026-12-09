import Proofs.P256PublicKey.GeneratorBridge
import Lean.Util.CollectAxioms
open Lean Elab Command in
run_cmd do
  let name := ``Crypto.P256.PublicKey.derive_eq_ethlib
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun axiomName => !#[``propext, ``Classical.choice, ``Quot.sound].contains axiomName
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
