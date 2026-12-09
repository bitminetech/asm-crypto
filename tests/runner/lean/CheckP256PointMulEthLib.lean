import Proofs.P256PointMul.EthLibBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  for name in #[``Crypto.P256.PointMul.reference_eq_ethlib_mulBits,
      ``Crypto.P256.PointMul.reference_eq_ethlib_mul] do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
