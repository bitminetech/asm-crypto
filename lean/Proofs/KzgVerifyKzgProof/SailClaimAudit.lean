import Proofs.KzgVerifyImpl.SailClaimAudit

namespace Crypto.Kzg.VerifyKzgProof.SailClaimAudit

open Lean Meta Elab Command

private def verification := `Crypto.Kzg.VerifyKzgProof.RISCV64.Stages.Journey
private def worker := `Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
private def validator := `Crypto.KzgValidateG1.RISCV64.Execution

private def scheduleArguments (goal : Expr) (relation : Name) (count : Nat) :
    MetaM (Option (Array Expr)) := do
  let goal ← whnf goal
  let args := goal.getAppArgs
  if goal.getAppFn.isConstOf relation && args.size == count then
    return some args
  return none

private def sameArgs (a b : Array Expr) : MetaM Bool := do
  unless a.size == b.size do return false
  for i in [:a.size] do
    unless ← isDefEq a[i]! b[i]! do return false
  return true

private def segment (fields : Array Expr) (tag : Name) :
    MetaM (Option (Array Expr)) := do
  let mut paths := #[]
  for field in fields do
    if let some args ← scheduleArguments (← inferType field) tag 8 then
      paths := paths.push args
  let #[run] := paths | return none
  return some run

/-- Every step carries both the serial state and the live CPU. Check the live
    endpoints, the actual ambient schedule, the observed events and the tick. -/
def composed : MetaM Bool := do
  unless ← Crypto.Kzg.VerifyImpl.SailClaimAudit.composed do return false
  unless ← Crypto.SailClaimAudit.kzgExecutionChecked do return false
  let .inductInfo info ← getConstInfo verification | return false
  let [known,point,join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo known).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let some path ← segment fields worker | return false
    sameArgs path #[a[0]!,a[2]!,a[3]!,a[4]!,a[6]!,a[7]!,a[8]!,a[10]!]) do return false
  unless ← forallTelescopeReducing (← getConstInfo point).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let some path ← segment fields validator | return false
    let held ← mkAppM `Crypto.Baseline.BorrowScope.protected #[a[0]!]
    let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[2]!]
    let trace ← mkAppM `List.map #[mkConst `Crypto.Kzg.VerifyKzgProof.RISCV64.Point.row,path[5]!]
    unless ← isDefEq trace a[7]! do return false
    sameArgs path #[held,env,a[3]!,a[4]!,a[6]!,path[5]!,a[8]!,a[10]!]) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let mut parts := #[]
    for field in fields do
      if let some path ← scheduleArguments (← inferType field) verification 11 then
        parts := parts.push path
    let #[left,right] := parts | return false
    let events ← mkAppM `List.append #[left[7]!,right[7]!]
    let len ← mkAppM `List.length #[left[7]!]
    let tick ← mkAppM `HAdd.hAdd #[a[3]!,len]
    return (← sameArgs (left.extract 0 7) (a.extract 0 7)) &&
      (← sameArgs (right.extract 0 3) (a.extract 0 3)) &&
      (← isDefEq tick right[3]!) && (← sameArgs (left.extract 8 11) (right.extract 4 7)) &&
      (← isDefEq events a[7]!) && (← sameArgs (right.extract 8 11) (a.extract 8 11))

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity verification 11 then return 1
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
  unless ← composed do
    throwError "{name}: KZG verification must connect all checked Sail segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited KZG verification Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.Kzg.VerifyKzgProof.SailClaimAudit
