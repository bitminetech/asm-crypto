import Proofs.KzgShiftVals
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Kzg.ShiftVals.ARM64.kzg_shift_vals.equal,
    ``Crypto.Kzg.ShiftVals.X86_64.kzg_shift_vals.equal,
    ``Crypto.Kzg.ShiftVals.RISCV64.kzg_shift_vals.equal]
  for name in names do
    let axioms ← collectAxioms name
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
