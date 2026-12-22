import Proofs.KzgCellBatchAll
import Proofs.KzgVerifyImpl.SailClaimAudit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
open Crypto.Kzg.CellChallenge.RISCV64 (Image WideExecution ScalarRun)
open Crypto.Kzg.CellChallenge.RISCV64.Qualified (Enough)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Entrance.Challenge (target)

/-- Audit both sides of the transition to the wide hash schedule. -/
theorem hashSegment {ctx : Context} {img : Image} {env : Ambient ctx.parent}
    {tick : Nat} {m n : Machine} {x y : CPU} {log : Log}
    (h : Hashing ctx img env tick m x log n y) :
    ∃ (c : Enough img (target ctx.place))
      (a : Crypto.Kzg.CellChallenge.RISCV64.Ambient c.body ctx.parent), ∃ tail,
      a.schedule = env.schedule ∧ a.firstTick = tick + c.head.length ∧
      ScalarRun env.schedule tick m x c.head a.machine a.first ∧
      WideExecution a tail (y,n) ∧ log = nativeEvents (c.head ++ tail) := by
  cases h with
  | run c a schedule start guard body => exact ⟨c,a,_,schedule,start,guard,body,rfl⟩

end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Entrance
open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)

/-- The child retires on the incoming live machine, and the wrapper resumes on
    the resulting live machine at the tick after the child's final observation. -/
theorem executionSegments {ctx : Context} {u t : CPU} {d : Driver ctx u}
    {rom : Region → Prop} {next : Option Session} {v : Input} {xs : Transform.Log}
    (h : Executed d rom next v xs t) :
    ∃ k, StateAgrees k t ∧ SystemRegistersAgree d.machine k ∧
      (Scheduled ctx (Callee ctx) d.env 0 d.machine u (nativeEvents xs) k t ∨
       ∃ (job : Session) (route : Delegated ctx.parent (job.area rom))
         (head log tail : Transform.Log) (m n : Machine) (x y : CPU)
         (board : ScalarBoard m) (state : StateAgrees m x),
         next = some job ∧ job.base = Publish.target ctx.place ∧ xs = head ++ log ++ tail ∧
         Scheduled ctx (Callee ctx) d.env 0 d.machine u (nativeEvents head) m x ∧
         Retirement (invoke d head.length route board state).ambient.schedule 0 m x log n y ∧
         Scheduled ctx (Callee ctx) d.env (head.length + log.length) n y (nativeEvents tail) k t) := by
  cases h with
  | stop run state system => exact ⟨_,state,system,.inl run⟩
  | publish selection base route start board state call finish last system =>
    obtain ⟨_,_,_,_,_,_,_,retired,_,_⟩ := call
    exact ⟨_,last,system,.inr ⟨_,route,_,_,_,_,_,_,_,board,state,selection,base,rfl,start,retired,finish⟩⟩

end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native

namespace Crypto.Kzg.CellSailAudit
open Lean Meta Elab Command
open private Crypto.SailClaimAudit.scalarScheduleChecked from Proofs.SailClaimAudit

private def verify := `Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
private def recover := `Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
private def worker := `Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
private def validator := `Crypto.KzgValidateG1.RISCV64.Execution
private def hash := `Crypto.Kzg.CellChallenge.RISCV64.WideExecution
private def combine := `Crypto.Kzg.G1Lincomb.RISCV64.SailRun
private def pair := `Crypto.BlsPairingCheck.RISCV64.SailPath
private def roots := `Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.SailRun
private def chain := `Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase.Chain
private def fft := `Crypto.Kzg.Fft.RISCV64.SailRun
private def inverse := `Crypto.Kzg.BatchInverse.RISCV64.SailRun
private def power := `Crypto.Kzg.FrPow.RISCV64.SailRun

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

private def pieces (base : Name) : List (Name × List Name) :=
  if base == verify then
    [(`Hashing,[hash]),(`Multiplying,[worker]),(`Combining,[combine]),(`Decoder,[validator,worker]),
     (`Generating,[roots]),(`Interpolating,[chain]),(`Exponentiating,[power]),
     (`PointWork,[worker]),(`Checking,[pair])]
  else
    [(`Decoder,[worker]),(`Generating,[roots]),(`Multiplying,[worker]),
     (`FftCall,[fft]),(`BatchInverseCall,[inverse]),(`Twisting,[chain])]

/-- Check that the actual RAM schedule, tick, Sail machine, CPU and observations
    are passed through each constructor, including the observation conversion. -/
private def leaf (tag ctor child : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo ctor).type fun fields goal => do
    let path ← inferType fields.back!
    if child == hash then
      let guard ← inferType fields[fields.size - 2]!
      return path.isAppOf hash && guard.isAppOf `Crypto.Kzg.CellChallenge.RISCV64.ScalarRun
    let some a ← scheduleArguments goal tag 8 | return false
    let size := if child == combine || child == fft then 9 else 8
    unless path.isAppOfArity child size do throwError "Unexpected schedule {path}"
    let args := path.getAppArgs
    let env ← if child == worker then pure a[1]! else
      mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
    let e := args[size-3]!
    let log ← if child == validator then
        mkAppM `List.map #[mkConst ``Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row,e]
      else if child == worker || child == pair then pure e
      else mkAppM `Crypto.BlsFp12Frobenius.RISCV64.nativeEvents #[e]
    unless ← isDefEq a[5]! log do return false
    sameArgs (args.extract (size-7) size) #[env,a[2]!,a[3]!,a[4]!,e,a[6]!,a[7]!]

private def calls (baseName : Name) : MetaM Bool := do
  let pieces := pieces baseName
  let callee := baseName ++ `Callee
  let .inductInfo info ← getConstInfo callee | return false
  unless info.ctors.length == pieces.length do return false
  for outer in info.ctors, (piece,children) in pieces do
    let tag := baseName ++ piece
    unless ← forallTelescopeReducing (← getConstInfo outer).type (fun fields goal => do
      let size := if baseName == verify then 9 else 8
      let some a ← scheduleArguments goal callee size | return false
      let some b ← scheduleArguments (← inferType fields.back!) tag (if piece == `Hashing then 9 else 8)
        | return false
      if b.size == a.size then sameArgs a b else sameArgs (a.eraseIdx! 1) b) do
      throwError "Sail dispatch mismatch in {outer}"
    let .inductInfo stage ← getConstInfo tag | return false
    unless stage.ctors.length == children.length do return false
    for ctor in stage.ctors, child in children do
      unless ← leaf tag ctor child do throwError "Sail segment mismatch in {ctor}"
  return true

private def composed (baseName : Name) : MetaM Bool := do
  let verification := baseName ++ `Scheduled
  unless ← Crypto.Kzg.VerifyImpl.SailClaimAudit.composed do return false
  unless ← Crypto.SailClaimAudit.kzgExecutionChecked do return false
  unless ← Crypto.SailClaimAudit.scalarScheduleChecked combine do return false
  unless ← Crypto.SailClaimAudit.scalarScheduleChecked fft do return false
  unless ← calls baseName do return false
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

private partial def countConclusions (base : Name) (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if base == recover && goal.isAppOfArity (recover ++ `Executed) 8 then return 1
  if base == verify && goal.isAppOfArity (verify ++ `Scheduled) 9 then
    return if goal.getAppArgs[1]!.isAppOfArity (verify ++ `Callee) 2 then 1 else 0
  if goal.isAppOfArity `And 2 then
    let args := goal.getAppArgs
    let first ← countConclusions base args[0]! remaining
    return first + (← countConclusions base args[1]! (remaining - first))
  if goal.isAppOfArity `Exists 2 then
    let args := goal.getAppArgs
    return ← withLocalDeclD `witness args[0]! fun w => countConclusions base (mkApp args[1]! w) remaining
  match goal with
  | .forallE name domain body binder =>
    withLocalDecl name binder domain fun var => countConclusions base (body.instantiate1 var) remaining
  | _ => return 0

def check (name : Name) : CommandElabM Unit := liftTermElabM do
  let base := if name == ``Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.kzg_verify_cell_kzg_proof_batch.equal then verify else recover
  unless ← composed base do
    throwError "{name}: KZG cell must connect all checked Sail segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions base projected count) == count do
        throwError "{name}: {field} does not conclude the audited KZG cell Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.Kzg.CellSailAudit
