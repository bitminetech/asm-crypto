import Proofs.BlsG1Affine.RISCVAmbient
import Lean

namespace Crypto.BlsG1Affine.SailClaimAudit

open Lean Meta Elab Command

private def affinePath : Name := `Crypto.BlsG1Affine.RISCV64.SailPath

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity affinePath 9 then return 1
  if goal.isAppOfArity `And 2 then
    let args := goal.getAppArgs
    let first ← countConclusions args[0]! remaining
    return first + (← countConclusions args[1]! (remaining - first))
  if goal.isAppOfArity `Exists 2 then
    let args := goal.getAppArgs
    return ← withLocalDeclD `witness args[0]! fun w => countConclusions (mkApp args[1]! w) remaining
  match goal with
  | .forallE name domain body binder =>
    withLocalDecl name binder domain fun var => countConclusions (body.instantiate1 var) remaining
  | _ => return 0

def check (name : Name) : CommandElabM Unit := liftTermElabM do
  for (ctor, expected) in #[
      (`Crypto.BlsG1Affine.RISCV64.SailPath.segment, `Crypto.P256.ModAdd.RISCV64.Linked.SailRun),
      (`Crypto.BlsG1Affine.RISCV64.SailPath.inverse, `Crypto.BlsG1Affine.RISCV64.InverseSchedule),
      (`Crypto.BlsG1Affine.RISCV64.SailPath.multiply, `Crypto.BlsFpPow.RISCV64.Standard.ProductSail)] do
    forallTelescope (← getConstInfo ctor).type fun args _ => do
      unless (← inferType args.back!).isAppOf expected do
        throwError "{ctor}: missing linked Sail execution"
  let composition := (← getConstInfo `Crypto.BlsG1Affine.RISCV64.InverseSchedule.retires).type
  for field in #[`Crypto.BlsFpPow.RISCV64.Standard.ProductSail,
      `Crypto.BlsFpPow.RISCV64.Standard.SailPath, `Crypto.RISCV64.SailPort.resumeRAM] do
    unless (composition.find? fun e => e.isConstOf field).isSome do
      throwError "{name}: inverse retirement is missing {field}"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited G1 affine Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsG1Affine.SailClaimAudit
