import Proofs.SailClaimAudit
import Proofs.BlsPairingCheck.SailClaimAudit

namespace Crypto.BlsCoreVerifyPoint.SailClaimAudit

open Lean Meta Elab Command

private def pairingPath := `Crypto.BlsPairingCheck.RISCV64.SailPath
private def hashPath := `Crypto.BlsHashToG2Point.RISCV64.Stages.Scheduled
private def retirement := `Crypto.BlsClearCofactor.RISCV64.Retirement
private def verification := `Crypto.BlsCoreVerifyPoint.RISCV64.Stages.Scheduled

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

private def joins (a b goal : Array Expr) (offset : Nat) : MetaM Bool := do
  let events ← mkAppM `List.append #[a[offset+3]!,b[offset+3]!]
  let len ← mkAppM `List.length #[a[offset+3]!]
  let tick ← mkAppM `HAdd.hAdd #[goal[offset]!,len]
  return (← sameArgs (a.extract 0 (offset+3)) (goal.extract 0 (offset+3))) &&
    (← sameArgs (b.extract 0 offset) (goal.extract 0 offset)) &&
    (← isDefEq tick b[offset]!) && (← isDefEq a[offset+4]! b[offset+1]!) &&
    (← isDefEq a[offset+5]! b[offset+2]!) && (← isDefEq events goal[offset+3]!) &&
    (← isDefEq b[offset+4]! goal[offset+4]!) && (← isDefEq b[offset+5]! goal[offset+5]!)

/-- Check that every leaf keeps the same machine, schedule, live CPU and clock.
Only ordinary access traces are lifted. Pairing observations are preserved verbatim. -/
def composed : MetaM Bool := do
  unless ← Crypto.SailClaimAudit.hashPointScheduleChecked do return false
  unless ← Crypto.BlsPairingCheck.SailClaimAudit.composed pairingPath do return false
  let .inductInfo info ← getConstInfo verification | return false
  let [native, hash, pairing, join] := info.ctors | return false
  for (ctor, child, count) in [(native, retirement, 8), (hash, hashPath, 10), (pairing, pairingPath, 8)] do
    unless ← forallTelescopeReducing (← getConstInfo ctor).type (fun fields goal => do
      let some a ← scheduleArguments goal verification 8 | return false
      let mut paths := #[]
      for field in fields do
        if let some path ← scheduleArguments (← inferType field) child count then
          paths := paths.push path
      let #[run] := paths | return false
      let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
      if ctor == pairing then
        return ← sameArgs run (a.set! 1 env)
      let idx := if ctor == hash then 6 else 5
      let trace ← mkAppM `Crypto.BlsFp12Frobenius.RISCV64.nativeEvents #[run[idx]!]
      unless ← isDefEq trace a[5]! do return false
      if ctor == hash then
        return ← sameArgs run #[a[0]!,a[1]!,a[2]!,a[3]!,run[4]!,a[4]!,run[6]!,a[6]!,run[8]!,a[7]!]
      let held ← mkAppM `Crypto.Baseline.BorrowScope.protected #[a[0]!]
      sameArgs run #[held,env,a[2]!,a[3]!,a[4]!,run[5]!,a[6]!,a[7]!]) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some a ← scheduleArguments goal verification 8 | return false
    let mut parts := #[]
    for field in fields do
      if let some path ← scheduleArguments (← inferType field) verification 8 then
        parts := parts.push path
    let #[left,right] := parts | return false
    joins left right a 2

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity verification 8 then return 1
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
    throwError "{name}: core point verification must connect all checked Sail segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited core point verification Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsCoreVerifyPoint.SailClaimAudit
