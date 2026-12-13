import Proofs.BlsG2Affine.SailClaimAudit
import Proofs.BlsG2Compress.RISCVEqual

namespace Crypto.BlsG2Compress.SailClaimAudit

open Lean Meta Elab Command

private partial def countSchedules (goal : Expr) : MetaM Nat := do
  let goal ← whnf goal
  if goal.isAppOf ``Crypto.BlsG2Compress.RISCV64.PhysicalPath then
    return 1
  if goal.isAppOfArity `And 2 then
    let args := goal.getAppArgs
    return (← countSchedules args[0]!) + (← countSchedules args[1]!)
  if goal.isAppOfArity `Exists 2 then
    let args := goal.getAppArgs
    return ← withLocalDeclD `witness args[0]! fun w => countSchedules (mkApp args[1]! w)
  match goal with
  | .forallE name domain body binder =>
    withLocalDecl name binder domain fun var => countSchedules (body.instantiate1 var)
  | _ => return 0

def check (name : Name) : CommandElabM Unit := liftTermElabM do
  unless ← Crypto.BlsFp6Inverse.SailClaimAudit.composed ``Crypto.BlsG2Affine.RISCV64.SailPath do
    throwError "{name}: missing audited affine and inversion retirement"
  let .thmInfo execution ← getConstInfo ``Crypto.BlsG2Compress.RISCV64.Native.physical
    | throwError "{name}: missing complete Sail retirement theorem"
  for child in #[``Crypto.BlsG2Compress.RISCV64.wrapper_actual, ``Crypto.BlsG2Compress.RISCV64.affine_actual,
      ``Crypto.BlsG2Compress.RISCV64.BytesNative.retire_ambient, ``Crypto.BlsG2Compress.RISCV64.sign_retire_ambient] do
    unless (execution.value.find? (·.isConstOf child)).isSome do
      throwError "{name}: complete Sail retirement omits {child}"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countSchedules projected) == count do
        throwError "{name}: {field} must conclude the linked Sail execution"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsG2Compress.SailClaimAudit
