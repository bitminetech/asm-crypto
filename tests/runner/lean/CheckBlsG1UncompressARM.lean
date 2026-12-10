import Proofs.BlsG1Uncompress.ARMImageEqual
import Lean.Util.CollectAxioms

example : Crypto.Baseline.Stateless.Equal Crypto.BlsG1Uncompress.ARM64.image.requirements :=
  Crypto.BlsG1Uncompress.ARM64.image.equal

example (bytes : Crypto.BlsFpNeg.FieldElement) :
    Crypto.BlsG1Uncompress.reference bytes =
      (EthLib.Cryptography.Bls.G1.uncompress bytes).toOption.map Crypto.BlsG1Uncompress.encodePoint := rfl

example (bytes : Crypto.BlsFpNeg.FieldElement) :
    Crypto.BlsG1Uncompress.schedule bytes = Crypto.BlsG1Uncompress.reference bytes :=
  Crypto.BlsG1Uncompress.schedule_eq_reference bytes

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Uncompress.ARM64.image.equal
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
