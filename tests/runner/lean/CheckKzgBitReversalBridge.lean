import Proofs.KzgBitReversal.EthLib
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.KzgBitReversal.reversed_eq_ethlib, ``Crypto.KzgBitReversal.reference_eq_ethlib] do
    let axioms ← collectAxioms name
    unless (axioms.filter fun axiomName => !allowed.contains axiomName).isEmpty do
      throwError "Forbidden axioms in {name}: {axioms}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
