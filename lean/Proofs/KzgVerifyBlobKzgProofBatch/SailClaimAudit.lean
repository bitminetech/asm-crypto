import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallee
import Proofs.KzgVerifyBlobKzgProof.SailClaimAudit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.SailClaimAudit
open Lean Meta Elab Command
open private Crypto.SailClaimAudit.scalarScheduleChecked from Proofs.SailClaimAudit
open private Crypto.Kzg.VerifyBlobKzgProof.SailClaimAudit.hashChecked from Proofs.KzgVerifyBlobKzgProof.SailClaimAudit

private def baseName := `Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
private def verification := baseName ++ `Scheduled
private def worker := `Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
private def validator := `Crypto.KzgValidateG1.RISCV64.Execution
private def hash := `Crypto.Kzg.Challenge.RISCV64.ScheduledHash
private def eval := `Crypto.Kzg.Evaluate.RISCV64.ScheduledEval
private def combine := `Crypto.Kzg.G1Lincomb.RISCV64.SailRun
private def pair := `Crypto.BlsPairingCheck.RISCV64.SailPath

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

private def pieces : List (Name × List Name) :=
  [(`Decoder,[validator,worker]),(`Computing,[hash,eval]),(`Encoding,[worker]),
   (`Randomizing,[hash,worker]),(`Multiplying,[worker]),(`Combining,[combine]),
   (`Preparing,[worker,worker]),(`PointWork,[worker,worker]),(`Flipping,[worker]),(`Checking,[pair])]

/-- Match the exact live state, machine, tick, environment, and observation lift
    for every constructor of each family of callees. -/
private def leaf (tag ctor child : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo ctor).type fun fields goal => do
    let some a ← scheduleArguments goal tag 8 | return false
    let path ← inferType fields.back!
    let size := if child == eval then 10 else if child == combine then 9 else 8
    unless path.isAppOfArity child size do return false
    let args := path.getAppArgs
    let env ← if child == validator || child == combine || child == pair then
        mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
      else pure a[1]!
    let e := args[size-3]!
    let log ← if child == validator then
        mkAppM `List.map #[mkConst ``Crypto.Kzg.VerifyKzgProof.RISCV64.Point.row,e]
      else if child == worker || child == pair then pure e
      else mkAppM `Crypto.BlsFp12Frobenius.RISCV64.nativeEvents #[e]
    unless ← isDefEq a[5]! log do return false
    sameArgs (args.extract (size-7) size) #[env,a[2]!,a[3]!,a[4]!,e,a[6]!,a[7]!]

private def calls : MetaM Bool := do
  let callee := baseName ++ `Callee
  let .inductInfo info ← getConstInfo callee | return false
  unless info.ctors.length == pieces.length do return false
  for outer in info.ctors, (piece,children) in pieces do
    let tag := baseName ++ piece
    unless ← forallTelescopeReducing (← getConstInfo outer).type (fun fields goal => do
      let some a ← scheduleArguments goal callee 8 | return false
      let some b ← scheduleArguments (← inferType fields.back!) tag 8 | return false
      sameArgs a b) do return false
    let .inductInfo stage ← getConstInfo tag | return false
    unless stage.ctors.length == children.length do return false
    for ctor in stage.ctors, child in children do
      unless ← leaf tag ctor child do throwError "Sail segment mismatch in {ctor}"
  return true

def composed : MetaM Bool := do
  unless ← Crypto.Kzg.VerifyImpl.SailClaimAudit.composed do return false
  unless ← Crypto.SailClaimAudit.kzgExecutionChecked do return false
  unless ← Crypto.Kzg.VerifyBlobKzgProof.SailClaimAudit.hashChecked do return false
  unless ← Crypto.SailClaimAudit.scalarScheduleChecked combine do return false
  unless ← calls do return false
  let .inductInfo info ← getConstInfo verification | return false
  let [wrapper,call,join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo wrapper).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 9 | return false
    let some path ← scheduleArguments (← inferType fields.back!) worker 8 | return false
    sameArgs (path.extract 1 8) (a.extract 2 9)) do return false
  unless ← forallTelescopeReducing (← getConstInfo call).type (fun fields goal => do
    let some a ← scheduleArguments goal verification 9 | return false
    isDefEq (← inferType fields.back!) (mkAppN a[1]! (a.extract 2 9))) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some a ← scheduleArguments goal verification 9 | return false
    let mut parts := #[]
    for field in fields do
      if let some path ← scheduleArguments (← inferType field) verification 9 then
        parts := parts.push path
    let #[left,right] := parts | return false
    let events ← mkAppM `List.append #[left[6]!,right[6]!]
    let len ← mkAppM `List.length #[left[6]!]
    let tick ← mkAppM `HAdd.hAdd #[a[3]!,len]
    return (← sameArgs (left.extract 0 6) (a.extract 0 6)) &&
      (← sameArgs (right.extract 0 3) (a.extract 0 3)) &&
      (← isDefEq tick right[3]!) && (← sameArgs (left.extract 7 9) (right.extract 4 6)) &&
      (← isDefEq events a[6]!) && (← sameArgs (right.extract 7 9) (a.extract 7 9))

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity verification 9 then
    let args := goal.getAppArgs
    let child ← mkAppM (baseName ++ `Callee) #[args[0]!]
    return if ← isDefEq args[1]! child then 1 else 0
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
    throwError "{name}: KZG blob batch must connect all checked Sail segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited KZG blob batch Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.Kzg.VerifyBlobKzgProofBatch.SailClaimAudit
