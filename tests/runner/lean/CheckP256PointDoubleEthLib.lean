import Proofs.P256PointDouble.EthLibBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  for name in #[``Crypto.P256.PointDouble.reference_eq_ethlib_double,
      ``Crypto.P256.PointDouble.infinity_double,
      ``Crypto.P256.PointDouble.zero_y_double] do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
