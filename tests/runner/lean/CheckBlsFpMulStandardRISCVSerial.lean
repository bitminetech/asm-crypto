import Proofs.BlsFpMul.RISCVStandardSerial
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let name := ``Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms name
  let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
  unless forbidden.isEmpty do
    throwError "Forbidden axioms in {name}: {forbidden}"
  logInfo m!"AXIOMS PASS {name}: {axioms}"
