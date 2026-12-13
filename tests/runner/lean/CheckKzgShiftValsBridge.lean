import Proofs.KzgShiftVals
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[``Crypto.Kzg.ShiftVals.reference_from_residues,
    ``Crypto.Kzg.ShiftVals.ARM64.kzg_shift_vals.fpcr_preserved]
  for name in names do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
