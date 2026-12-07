import Lean.Elab.Command

namespace Crypto.P256.PointLoad.SailClaimAudit

open Lean Meta Elab Command

private def pathName : Name := `Crypto.P256.PointLoad.RISCV64.SailPath
private def officialSchedule : Name := `Crypto.RISCV64.SailPort.OpSchedule

private def arguments (goal : Expr) (relation : Name) (count : Nat) : MetaM (Option (Array Expr)) := do
  let goal ← whnf goal
  if goal.isAppOfArity relation count then return some goal.getAppArgs
  return none

private def sameArgs (a b : Array Expr) : MetaM Bool := do
  unless a.size == b.size do return false
  for i in [:a.size] do
    unless ← isDefEq a[i]! b[i]! do return false
  return true

def composed (relation : Name) : MetaM Bool := do
  let .inductInfo info ← getConstInfo relation | return false
  let mut constructors := #[0, 0, 0]
  for name in info.ctors do
    let kind ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← arguments goal relation 8 | return none
      let mut segments := #[]
      let mut paths := #[]
      for field in fields do
        let type ← inferType field
        if let some segment ← arguments type officialSchedule 13 then
          segments := segments.push segment
        if let some part ← arguments type relation 8 then
          paths := paths.push part
      if segments.isEmpty && paths.isEmpty then
        let events ← whnf args[5]!
        if events.getAppFn.isConstOf `List.nil &&
            (← isDefEq args[3]! args[6]!) && (← isDefEq args[4]! args[7]!) then
          return some 0
      if segments.size == 1 && paths.isEmpty then
        if ← sameArgs (segments[0]!.extract 5 13) args then return some 1
      if segments.isEmpty && paths.size == 2 then
        let before := paths[0]!
        let after := paths[1]!
        let events ← mkAppM `List.append #[before[5]!, after[5]!]
        let fuel ← mkAppM `List.length #[before[5]!]
        let tick ← mkAppM `HAdd.hAdd #[args[2]!, fuel]
        if (← sameArgs (before.extract 0 5) (args.extract 0 5)) &&
            (← sameArgs (after.extract 0 2) (args.extract 0 2)) &&
            (← isDefEq tick after[2]!) && (← isDefEq before[6]! after[3]!) &&
            (← isDefEq before[7]! after[4]!) && (← isDefEq events args[5]!) &&
            (← isDefEq after[6]! args[6]!) && (← isDefEq after[7]! args[7]!) then
          return some 2
      return none
    let some index := kind | return false
    constructors := constructors.modify index (· + 1)
  return constructors == #[1, 1, 1]

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity pathName 8 then return 1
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
  unless ← composed pathName do
    throwError "{name}: the point-load path must concatenate official Sail schedules"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[ (`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited P-256 Sail path"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.P256.PointLoad.SailClaimAudit
