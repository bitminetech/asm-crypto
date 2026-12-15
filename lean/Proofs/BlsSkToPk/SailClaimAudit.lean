import Proofs.BlsG1Affine.SailClaimAudit

namespace Crypto.BlsSkToPk.SailClaimAudit

open Lean Meta Elab Command

private def affinePath : Name := `Crypto.BlsG1Affine.RISCV64.SailPath

private structure Parts where
  parent : Nat := 0
  wrapper : Nat := 0
  affine : Nat := 0
  fieldCalls : Nat := 0
  deriving BEq

private def Parts.add (a b : Parts) : Parts :=
  ⟨a.parent + b.parent, a.wrapper + b.wrapper, a.affine + b.affine, a.fieldCalls + b.fieldCalls⟩

private partial def scheduleParts (goal : Expr) : MetaM Parts := do
  let mut goal := goal
  while true do
    if goal.isAppOf `Crypto.BlsSkToPk.RISCV64.SailRun then return {parent := 1}
    if goal.isAppOf `Crypto.P256.ModAdd.RISCV64.Linked.SailRun then return {wrapper := 1}
    if goal.isAppOf affinePath then return {affine := 1}
    if goal.isAppOf `Crypto.BlsG1Compress.RISCV64.PolySailRun then return {fieldCalls := 1}
    if goal.isAppOfArity `Or 2 then
      let args := goal.getAppArgs
      let left ← scheduleParts args[0]!
      let right ← scheduleParts args[1]!
      if left == ⟨1,0,0,0⟩ && right == ⟨1,4,1,2⟩ then return right
      return {}
    if goal.isAppOfArity `And 2 then
      let args := goal.getAppArgs
      return (← scheduleParts args[0]!).add (← scheduleParts args[1]!)
    if goal.isAppOfArity `Exists 2 then
      let args := goal.getAppArgs
      return ← withLocalDeclD `witness args[0]! fun w => scheduleParts (mkApp args[1]! w)
    match goal with
    | .forallE name domain body binder =>
      return ← withLocalDecl name binder domain fun var => scheduleParts (body.instantiate1 var)
    | _ =>
      let next ← whnf goal
      if next == goal then return {}
      goal := next
  return {}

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
      unless (← scheduleParts projected) == ⟨2 * count, 4 * count, count, 2 * count⟩ do
        throwError "{name}: {field} must conclude the parser and return paths, with scheduled multiplication and compression on success"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsSkToPk.SailClaimAudit
