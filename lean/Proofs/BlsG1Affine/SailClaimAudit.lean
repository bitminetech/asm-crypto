import Proofs.BlsFp2Inverse.SailClaimAudit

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
  unless ← Crypto.BlsFp2Inverse.SailClaimAudit.inversionCompositionCheckedAt affinePath
      `Crypto.BlsG1Affine.RISCV64.inverseAt do
    throwError "{name}: G1 affine schedule must connect both official segments and audited Fp retirement"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited G1 affine Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsG1Affine.SailClaimAudit
