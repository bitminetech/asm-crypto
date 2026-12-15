import Proofs.BlsFp2Inverse.SailClaimAudit

namespace Crypto.BlsIsoMapG2.SailClaimAudit

open Lean Meta Elab Command

private def fp2Path : Name := `Crypto.BlsFp2Inverse.RISCV64.SailPath
private def official : Name := `Crypto.RISCV64.SailPort.OpSchedule
private def isogenyPath : Name := `Crypto.BlsIsoMapG2.RISCV64.SailPath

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

def composed (relation : Name) : MetaM Bool := do
  unless ← Crypto.BlsFp2Inverse.SailClaimAudit.inversionCompositionChecked fp2Path do return false
  let .inductInfo info ← getConstInfo relation | return false
  let mut counts := #[0, 0, 0, 0]
  for name in info.ctors do
    let index ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments goal relation 9 | return none
      let mut segments := #[]
      let mut children := #[]
      let mut continuations := #[]
      for field in fields do
        let type ← inferType field
        if let some segment ← scheduleArguments type official 13 then
          segments := segments.push segment
        if let some child ← scheduleArguments type fp2Path 9 then
          children := children.push child
        if let some tail ← scheduleArguments type relation 9 then
          continuations := continuations.push tail
      if continuations.isEmpty && children.isEmpty && segments.isEmpty then
        let events ← whnf args[6]!
        if events.getAppFn.isConstOf `List.nil &&
            (← isDefEq args[4]! args[7]!) && (← isDefEq args[5]! args[8]!) then
          return some 0
      if segments.size == 1 && continuations.isEmpty && children.isEmpty then
        let segment := segments[0]!
        let protectedBytes ← mkAppM `Crypto.Baseline.BorrowScope.protected #[args[0]!]
        let direct := #[protectedBytes, args[1]!] ++ args.extract 3 9
        if ← sameArgs (segment.extract 5 13) direct then return some 1
      if children.size == 1 && segments.isEmpty && continuations.isEmpty then
        if ← sameArgs children[0]! args then return some 2
      if continuations.size == 2 && segments.isEmpty && children.isEmpty then
        let front := continuations[0]!
        let back := continuations[1]!
        let events ← mkAppM `List.append #[front[6]!, back[6]!]
        let size ← mkAppM `List.length #[front[6]!]
        let tick ← mkAppM `HAdd.hAdd #[args[3]!, size]
        if (← sameArgs (front.extract 0 6) (args.extract 0 6)) &&
            (← sameArgs (back.extract 0 3) (args.extract 0 3)) &&
            (← isDefEq tick back[3]!) && (← isDefEq front[7]! back[4]!) &&
            (← isDefEq front[8]! back[5]!) && (← isDefEq events args[6]!) &&
            (← isDefEq back[7]! args[7]!) && (← isDefEq back[8]! args[8]!) then
          return some 3
      return none
    let some i := index | return false
    counts := counts.modify i (· + 1)
  return counts == #[1, 1, 1, 1]

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity isogenyPath 9 then return 1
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
  unless ← composed isogenyPath do
    throwError "{name}: isogeny schedule must connect both official segments and audited Fp2 retirement"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited isogeny Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsIsoMapG2.SailClaimAudit
