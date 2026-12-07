import Proofs.BlsG1Affine.SailClaimAudit

namespace Crypto.BlsG1Compress.SailClaimAudit

open Lean Meta Elab Command

private def affinePath : Name := `Crypto.BlsG1Affine.RISCV64.SailPath

private structure Parts where
  wrapper : Nat := 0
  affine : Nat := 0
  fieldCalls : Nat := 0
  deriving BEq

private def Parts.add (a b : Parts) : Parts :=
  ⟨a.wrapper + b.wrapper, a.affine + b.affine, a.fieldCalls + b.fieldCalls⟩

private partial def scheduleParts (goal : Expr) : MetaM Parts := do
  let mut goal := goal
  while true do
    if goal.isAppOf `Crypto.P256.ModAdd.RISCV64.Linked.SailRun then return {wrapper := 1}
    if goal.isAppOf affinePath then return {affine := 1}
    if goal.isAppOf `Crypto.BlsG1Compress.RISCV64.PolySailRun then return {fieldCalls := 1}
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
  unless ← Crypto.BlsFp2Inverse.SailClaimAudit.inversionCompositionCheckedAt affinePath
      `Crypto.BlsG1Affine.RISCV64.inverseAt do
    throwError "{name}: expected audited affine conversion and inverse retirement"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← scheduleParts projected) == ⟨4 * count, count, 2 * count⟩ do
        throwError "{name}: {field} must conclude the four wrapper segments and three scheduled child calls"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsG1Compress.SailClaimAudit
