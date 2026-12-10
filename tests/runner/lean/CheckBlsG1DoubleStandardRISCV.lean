import Proofs.BlsG1Double.RISCVStandardAmbient
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsG1Double.Standard.RISCV64.Ambient.bls_g1_double.equal
  let axioms ← collectAxioms name
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := axioms.filter fun n => !allowed.contains n
  unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
