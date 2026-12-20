import Proofs.KzgVerifyImpl.SailClaimAudit

namespace Crypto.Kzg.VerifyBlobKzgProof.SailClaimAudit

open Lean Meta Elab Command

private def verification := `Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.Journey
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

private def hash := `Crypto.Kzg.Challenge.RISCV64.ScheduledHash
private def eval := `Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages.Evaluating

private def native (es : Expr) : MetaM Expr :=
  mkAppM `Crypto.BlsFp12Frobenius.RISCV64.nativeEvents #[es]

private def hashChecked : MetaM Bool := do
  let .inductInfo info ← getConstInfo hash | return false
  let [regular,sha,join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo regular).type (fun fields goal => do
    let some a ← scheduleArguments goal hash 8 | return false
    let some path ← segment fields worker | return false
    sameArgs path (a.set! 5 (← native a[5]!))) do return false
  unless ← forallTelescopeReducing (← getConstInfo sha).type (fun fields goal => do
    let some a ← scheduleArguments goal hash 8 | return false
    let eq ← whnf (← inferType fields.back!)
    unless eq.isAppOfArity `Eq 3 do return false
    let run := eq.getAppArgs[1]!
    let result := eq.getAppArgs[2]!
    unless run.isAppOfArity `Crypto.RISCV64.SailPort.runScheduled 7 &&
        result.isAppOfArity `Option.some 2 do return false
    let fuel ← mkAppM `List.length #[a[5]!]
    let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
    let input := run.getAppArgs
    unless ← sameArgs #[input[1]!, input[3]!, input[4]!, input[5]!, input[6]!]
      #[env, a[2]!, a[3]!, a[4]!, fuel] do return false
    let mut tail := result.appArg!
    let trace ← mkAppM `List.flatten #[a[5]!]
    for expected in #[a[6]!, a[7]!, trace] do
      unless tail.isAppOfArity `Prod.mk 4 && (← isDefEq tail.getAppArgs[2]! expected) do return false
      tail := tail.appArg!
    return true) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some a ← scheduleArguments goal hash 8 | return false
    let mut parts := #[]
    for field in fields do
      if let some path ← scheduleArguments (← inferType field) hash 8 then
        parts := parts.push path
    let #[l,r] := parts | return false
    let len ← mkAppM `List.length #[l[5]!]
    let tick ← mkAppM `HAdd.hAdd #[a[2]!,len]
    let trace ← mkAppM `List.append #[l[5]!,r[5]!]
    return (← sameArgs (l.extract 0 5) (a.extract 0 5)) &&
      (← sameArgs r #[a[0]!,a[1]!,tick,l[6]!,l[7]!,r[5]!,a[6]!,a[7]!]) && (← isDefEq a[5]! trace)

private def evalChecked : MetaM Bool := do
  let .inductInfo info ← getConstInfo eval | return false
  let [pass] := info.ctors | return false
  forallTelescopeReducing (← getConstInfo pass).type fun fields goal => do
    let some a ← scheduleArguments goal eval 11 | return false
    let run ← inferType fields.back!
    unless run.isAppOfArity `Crypto.Kzg.Evaluate.RISCV64.ScheduledEval 10 do return false
    sameArgs (run.getAppArgs.extract 3 10) #[a[2]!,a[3]!,a[4]!,a[6]!,a[7]!,a[8]!,a[10]!]

/-- Every step carries both the serial state and the live CPU. Check the live
    endpoints, the actual ambient schedule, the observed events and the tick. -/
def composed : MetaM Bool := do
  unless ← Crypto.Kzg.VerifyImpl.SailClaimAudit.composed do return false
  unless ← Crypto.SailClaimAudit.kzgExecutionChecked do return false
  let .inductInfo info ← getConstInfo verification | return false
  unless ← hashChecked do return false
  unless ← evalChecked do return false
  let [known,challenge,evaluate,point,join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo known).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let some path ← segment fields worker | return false
    sameArgs path #[a[0]!,a[2]!,a[3]!,a[4]!,a[6]!,a[7]!,a[8]!,a[10]!]) do return false
  unless ← forallTelescopeReducing (← getConstInfo challenge).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let some path ← segment fields hash | return false
    unless ← isDefEq a[7]! (← native path[5]!) do return false
    sameArgs path #[a[0]!,a[2]!,a[3]!,a[4]!,a[6]!,path[5]!,a[8]!,a[10]!]) do return false
  unless ← forallTelescopeReducing (← getConstInfo evaluate).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 11 | return false
    let some path ← scheduleArguments (← inferType fields.back!) eval 11 | return false
    sameArgs (path.set! 7 (← native path[7]!)) a) do return false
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

end Crypto.Kzg.VerifyBlobKzgProof.SailClaimAudit
