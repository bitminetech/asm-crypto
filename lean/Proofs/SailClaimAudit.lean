import Lean.Elab.Command

/-! Check that a registered RV64 equality still states Sail execution in its
safety result and in both executions in its timing result. -/

namespace Crypto.SailClaimAudit

open Lean Meta Elab Command

private def scheduleRelations : Array Name := #[
  `Crypto.RISCV64.SailPort.OpSchedule,
  `Crypto.Keccak256.RISCV64.SailSchedule,
  `Crypto.HMACSHA256.RISCV64.LinkedSailRun,
  `AES128GHASH.RV64.ScheduledSail]

private def isSailRun (e : Expr) : Bool :=
  let fn := e.getAppFn
  if fn.isConstOf `Crypto.RISCV64.SailPort.runScheduled ||
      fn.isConstOf `Crypto.RISCV64.SailPort.runToReturn then true
  else if e.isAppOfArity `EStateM.run 5 then
    e.getAppArgs[3]!.getAppFn.isConstOf `Crypto.RISCV64.SailPort.runToReturn
  else false

/-- Only positive conclusions count. In particular, the type of a universal
binder may be an execution hypothesis and contributes no execution result. -/
private partial def executionConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if scheduleRelations.any (fun name => goal.getAppFn.isConstOf name) then return 1
  if goal.isAppOfArity `Eq 3 then
    let args := goal.getAppArgs
    return if isSailRun args[1]! || isSailRun args[2]! then 1 else 0
  if goal.isAppOfArity `And 2 then
    let args := goal.getAppArgs
    let first ← executionConclusions args[0]! remaining
    return first + (← executionConclusions args[1]! (remaining - first))
  if goal.isAppOfArity `Exists 2 then
    let args := goal.getAppArgs
    return ← withLocalDeclD `witness args[0]! fun witness =>
      executionConclusions (mkApp args[1]! witness) remaining
  match goal with
  | .forallE name domain body binder =>
    withLocalDecl name binder domain fun var =>
      executionConclusions (body.instantiate1 var) remaining
  | _ => return 0

def check (name : Name) : CommandElabM Unit := liftTermElabM do
  let info ← getConstInfo name
  forallTelescopeReducing info.type fun _ conclusion => do
    unless conclusion.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    let requirements := conclusion.appArg!
    for (field, minimum) in #[
      (`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let project := `Crypto.Baseline.Stateless.Requirements ++ field
      let count ← executionConclusions (mkApp (mkConst project) requirements) minimum
      unless count == minimum do
        throwError "{name}: {field} must conclude Sail execution ({minimum} required, {count} found)"
    logInfo m!"SAIL CLAIM PASS {name}"

def checkRegistered (names : Array Name) (expected : Nat) : CommandElabM Unit := do
  let riscv := names.filter fun name => name.components.contains `RISCV64
  unless riscv.size == expected do
    throwError "Expected {expected} registered RISC-V equality claims, found {riscv.size}"
  for name in riscv do
    check name

end Crypto.SailClaimAudit
