import Proofs.P256PointAdd.EthLibComplete
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  for name in #[``Crypto.P256.PointAdd.reference_eq_ethlib_add,
      ``Crypto.P256.PointAdd.zero_tuple_add_finite_counterexample] do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
