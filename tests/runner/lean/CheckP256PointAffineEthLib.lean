import Reference.P256PointAffineEthLib
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  for name in #[``Crypto.P256.PointAffine.reference_eq_ethlibPair,
      ``Crypto.P256.PointAffine.ethlibPoint_infinity,
      ``Crypto.P256.PointAffine.ethlibPoint_affine,
      ``Crypto.P256.PointAffine.reference_infinity] do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
