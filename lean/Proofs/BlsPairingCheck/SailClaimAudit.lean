import Proofs.BlsFinalExponentiation.SailClaimAudit

namespace Crypto.BlsPairingCheck.SailClaimAudit

open Lean Meta Elab Command

private def g1 := `Crypto.BlsG1Affine.RISCV64.SailPath
private def g2 := `Crypto.BlsG2Affine.RISCV64.SailPath
private def miller := `Crypto.BlsMillerLoop.RISCV64.SailPath
private def pairingPath := `Crypto.BlsPairingCheck.RISCV64.SailPath
private def multiply := `Crypto.BlsFp12MulStandard.RISCV64.SailPath
private def official := `Crypto.RISCV64.SailPort.OpSchedule
private def finalPath := `Crypto.BlsFinalExponentiation.RISCV64.SailPath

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

private def emptyPath (args : Array Expr) (offset : Nat) : MetaM Bool := do
  let events ← whnf args[offset+3]!
  return events.getAppFn.isConstOf `List.nil && (← isDefEq args[offset+1]! args[offset+4]!) &&
    (← isDefEq args[offset+2]! args[offset+5]!)

/-- Every branch must retire a checked segment or a registered child.
The projections retain the board, clock, CPU endpoints and full trace. -/
def composed (relation : Name) : MetaM Bool := do
  unless ← Crypto.BlsFinalExponentiation.SailClaimAudit.composed finalPath do return false
  let .inductInfo info ← getConstInfo relation | return false
  let mut counts := #[0,0,0,0,0,0,0,0]
  for name in info.ctors do
    let index ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments goal relation 8 | return none
      let mut parts := #[]
      let mut children : Array (Nat × Array Expr) := #[]
      for field in fields do
        let type ← inferType field
        if let some path ← scheduleArguments type relation 8 then parts := parts.push path
        if let some run ← scheduleArguments type official 13 then
          let held ← mkAppM `Crypto.Baseline.BorrowScope.protected #[args[0]!]
          unless ← isDefEq held run[5]! do return none
          children := children.push (1, #[args[0]!] ++ run.extract 6 13)
        if let some run ← scheduleArguments type g1 9 then
          children := children.push (2,run.extract 0 2 ++ run.extract 3 9)
        if let some run ← scheduleArguments type g2 9 then
          children := children.push (3,run.extract 0 2 ++ run.extract 3 9)
        if let some run ← scheduleArguments type multiply 9 then
          children := children.push (4,run.extract 0 2 ++ run.extract 3 9)
        if let some run ← scheduleArguments type miller 8 then
          children := children.push (5,run)
        if let some run ← scheduleArguments type finalPath 8 then
          children := children.push (6,run)
      if parts.isEmpty && children.isEmpty && (← emptyPath args 2) then return some 0
      if parts.isEmpty && children.size == 1 then
        let (tag,run) := children[0]!
        let trace ← if tag == 6 then pure run[5]! else
          mkAppM `Crypto.BlsFp12Frobenius.RISCV64.nativeEvents #[run[5]!]
        if ← sameArgs (run.set! 5 trace) args then return some tag
      if parts.size == 2 && children.isEmpty then
        if ← joins parts[0]! parts[1]! args 2 then return some 7
      return none
    let some i := index | return false
    counts := counts.modify i (· + 1)
  return counts == #[1,1,1,1,1,1,1,1]

private partial def countConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.isAppOfArity pairingPath 8 then return 1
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
  unless ← composed pairingPath do
    throwError "{name}: pairing check must connect all checked Sail segments"
  forallTelescopeReducing (← getConstInfo name).type fun _ goal => do
    unless goal.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 do
      throwError "{name}: expected a Stateless.Equal claim"
    for (field, count) in #[(`referenceAndSafety, 1), (`instructionTiming, 2)] do
      let projected := mkApp (mkConst (`Crypto.Baseline.Stateless.Requirements ++ field)) goal.appArg!
      unless (← countConclusions projected count) == count do
        throwError "{name}: {field} does not conclude the audited pairing check Sail schedule"
    logInfo m!"SAIL CLAIM PASS {name}"

end Crypto.BlsPairingCheck.SailClaimAudit
