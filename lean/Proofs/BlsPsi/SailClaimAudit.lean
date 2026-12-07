import Proofs.BlsPsi.RISCVNative
import Proofs.BlsFp6Inverse.SailClaimAudit

namespace Crypto.BlsPsi.SailClaimAudit

open Lean Meta Elab Command

private def official : Name := `Crypto.RISCV64.SailPort.OpSchedule
private def affinePath : Name := `Crypto.BlsG2Affine.RISCV64.SailPath
private def multiplyPath : Name := `Crypto.BlsPsi.RISCV64.MultiplySailPath
private def psiPath : Name := `Crypto.BlsPsi.RISCV64.SailPath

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

private def splice (args front back : Array Expr) (tickIndex : Nat) : MetaM Bool := do
  let eventIndex := tickIndex + 3
  let events ← mkAppM `List.append #[front[eventIndex]!, back[eventIndex]!]
  let size ← mkAppM `List.length #[front[eventIndex]!]
  let tick ← mkAppM `HAdd.hAdd #[args[tickIndex]!, size]
  return (← sameArgs (front.extract 0 eventIndex) (args.extract 0 eventIndex)) &&
    (← sameArgs (back.extract 0 tickIndex) (args.extract 0 tickIndex)) &&
    (← isDefEq tick back[tickIndex]!) &&
    (← isDefEq front[eventIndex+1]! back[tickIndex+1]!) &&
    (← isDefEq front[eventIndex+2]! back[tickIndex+2]!) &&
    (← isDefEq events args[eventIndex]!) &&
    (← sameArgs (back.extract (eventIndex+1) back.size) (args.extract (eventIndex+1) args.size))

private def multiplicationSchedule : MetaM Bool := do
  let .inductInfo info ← getConstInfo multiplyPath | return false
  let mut counts := #[0,0]
  for ctor in info.ctors do
    let kind ← forallTelescopeReducing (← getConstInfo ctor).type fun fields goal => do
      let some args ← scheduleArguments goal multiplyPath 8 | return none
      let mut segments := #[]
      let mut tails := #[]
      for field in fields do
        let type ← inferType field
        if let some segment ← scheduleArguments type official 13 then
          segments := segments.push (segment.extract 5 13)
        if let some tail ← scheduleArguments type multiplyPath 8 then
          tails := tails.push tail
      if segments.isEmpty && tails.isEmpty then
        let events ← whnf args[5]!
        if events.getAppFn.isConstOf `List.nil &&
            (← sameArgs (args.extract 3 5) (args.extract 6 8)) then return some 0
      if segments.size == 1 && tails.size == 1 then
        if ← splice args segments[0]! tails[0]! 2 then return some 1
      return none
    let some i := kind | return false
    counts := counts.modify i (· + 1)
  return counts == #[1,1]

private def psiSchedule : MetaM Bool := do
  unless ← Crypto.BlsFp6Inverse.SailClaimAudit.composed affinePath do return false
  unless ← multiplicationSchedule do return false
  let .inductInfo info ← getConstInfo psiPath | return false
  let mut counts := #[0,0,0,0]
  for ctor in info.ctors do
    let kind ← forallTelescopeReducing (← getConstInfo ctor).type fun fields goal => do
      let some args ← scheduleArguments goal psiPath 9 | return none
      let mut segments := #[]
      let mut affine := #[]
      let mut products := #[]
      let mut tails := #[]
      for field in fields do
        let type ← inferType field
        if let some segment ← scheduleArguments type official 13 then
          segments := segments.push segment
        if let some path ← scheduleArguments type affinePath 9 then
          affine := affine.push path
        if let some path ← scheduleArguments type multiplyPath 8 then
          products := products.push path
        if let some tail ← scheduleArguments type psiPath 9 then
          tails := tails.push tail
      if affine.isEmpty && products.isEmpty then
        if segments.size == 1 && tails.isEmpty then
          let protectedBytes ← mkAppM `Crypto.Baseline.BorrowScope.protected #[args[0]!]
          if ← sameArgs (segments[0]!.extract 5 13) (#[protectedBytes,args[1]!] ++ args.extract 3 9) then
            return some 0
        if segments.isEmpty && tails.size == 2 then
          if ← splice args tails[0]! tails[1]! 3 then return some 3
      if segments.isEmpty && tails.isEmpty then
        if affine.size == 1 && products.isEmpty then
          if ← sameArgs affine[0]! args then return some 1
        if products.size == 1 && affine.isEmpty then
          let protectedBytes ← mkAppM `Crypto.Baseline.BorrowScope.protected #[args[0]!]
          if ← sameArgs products[0]! (#[protectedBytes,args[1]!] ++ args.extract 3 9) then return some 2
      return none
    let some i := kind | return false
    counts := counts.modify i (· + 1)
  return counts == #[2,1,1,1]

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity psiPath 9 then return 1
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
  unless ← psiSchedule do
    throwError "{name}: Psi schedule must connect official wrapper and negation retirement, audited G2 affine, and official Fp2 multiplication segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited Psi Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsPsi.SailClaimAudit
