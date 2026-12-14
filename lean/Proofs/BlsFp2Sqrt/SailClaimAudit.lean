import Proofs.SailClaimAudit

namespace Crypto.BlsFp2Sqrt.SailClaimAudit

open Lean Meta Elab Command

private def fpPowSailPath := `Crypto.BlsFpPow.RISCV64.Standard.SailPath
private def officialSchedule := `Crypto.RISCV64.SailPort.OpSchedule

private def scheduleArguments (relation : Name) (goal : Expr) : MetaM (Option (Array Expr)) := do
  let goal ← whnf goal
  let args := goal.getAppArgs
  if goal.getAppFn.isConstOf relation && args.size ≥ 7 then
    return some (args.extract (args.size - 7) args.size)
  return none

private def zeroSchedule (args : Array Expr) : MetaM Bool := do
  let observations ← whnf args[4]!
  return observations.getAppFn.isConstOf `List.nil &&
    (← isDefEq args[2]! args[5]!) && (← isDefEq args[3]! args[6]!)

private def retirementBetween (field : Expr) (before after : Expr) : MetaM Bool := do
  let type ← whnf (← inferType field)
  unless type.isAppOfArity `Eq 3 do return false
  let left := type.getAppArgs[1]!
  let right := type.getAppArgs[2]!
  unless left.isAppOfArity `EStateM.run 5 &&
      left.getAppArgs[3]!.getAppFn.isConstOf `Crypto.RISCV64.SailPort.stepScalar &&
      right.getAppFn.isConstOf `EStateM.Result.ok do return false
  let resumed := left.getAppArgs[4]!
  unless resumed.getAppFn.isConstOf `Crypto.RISCV64.SailPort.resumeRAM do return false
  return (← isDefEq resumed.getAppArgs[0]! before) && (← isDefEq right.getAppArgs.back! after)

private def fp2SqrtSailPath := `Crypto.BlsFp2Sqrt.RISCV64.SailPath
private def fpInverseEnclosing := `Crypto.BlsFpInverse.RISCV64.Standard.EnclosingSail

private partial def withRetirementPremises {α : Type} (goal : Expr) (premises : Array Expr)
    (check : Array Expr → MetaM α) : MetaM α := do
  let goal ← whnf goal
  if goal.isAppOfArity `Exists 2 then
    let args := goal.getAppArgs
    withLocalDeclD `witness args[0]! fun witness =>
      withRetirementPremises (mkApp args[1]! witness) premises check
  else if goal.isAppOfArity `And 2 then
    let args := goal.getAppArgs
    withRetirementPremises args[0]! premises fun head =>
      withRetirementPremises args[1]! head check
  else
    check (premises.push goal)

private def inverseRetirementChecked (nested : Expr) : MetaM Bool := do
  unless ← Crypto.SailClaimAudit.officialCompositionChecked fpPowSailPath 2 do return false
  let args := nested.getAppArgs
  unless nested.getAppFn.isConstOf fpInverseEnclosing && args.size == 9 do return false
  withRetirementPremises nested #[] fun statements => do
    let mut scalar := #[]
    let mut exponentiation := #[]
    for statement in statements do
      if let some head ← scheduleArguments officialSchedule statement then
        scalar := scalar.push head
      if let some child ← scheduleArguments fpPowSailPath statement then
        exponentiation := exponentiation.push child
    unless scalar.size == 2 && exponentiation.size == 1 do return false
    let prelude := scalar[0]!
    let power := exponentiation[0]!
    let tail := scalar[1]!
    unless (← isDefEq prelude[0]! args[1]!) && (← isDefEq power[0]! args[1]!) &&
        (← isDefEq tail[0]! args[1]!) &&
        (← isDefEq prelude[1]! args[3]!) && (← isDefEq prelude[2]! args[4]!) &&
        (← isDefEq prelude[3]! args[5]!) &&
        (← isDefEq power[5]! tail[2]!) && (← isDefEq power[6]! tail[3]!) &&
        (← isDefEq tail[5]! args[7]!) && (← isDefEq tail[6]! args[8]!) do return false
    let next ← mkAppM `List.length #[prelude[4]!]
    let callTick ← mkAppM `HAdd.hAdd #[args[3]!, next]
    let childTick ← mkAppM `HAdd.hAdd #[callTick, mkNatLit 1]
    let count ← mkAppM `List.length #[power[4]!]
    let tailTick ← mkAppM `HAdd.hAdd #[childTick, count]
    unless (← isDefEq childTick power[1]!) && (← isDefEq tailTick tail[1]!) do return false
    let mut retires := false
    let mut traceAgrees := false
    let linked := mkApp (mkConst `Crypto.BlsFpInverse.RISCV64.Standard.callEvents) args[2]!
    let suffix ← mkAppM `List.append #[power[4]!, tail[4]!]
    let suffix ← mkAppM `List.append #[linked, suffix]
    let whole ← mkAppM `List.append #[prelude[4]!, suffix]
    for statement in statements do
      if statement.isAppOfArity `Eq 3 then
        let eq := statement.getAppArgs
        if (← isDefEq eq[1]! args[6]!) && (← isDefEq eq[2]! whole) then
          traceAgrees := true
        let hit ← withLocalDeclD `retirement statement fun field =>
          retirementBetween field prelude[5]! power[2]!
        if hit then retires := true
    return traceAgrees && retires

def sqrtCompositionChecked (relation : Name) : MetaM Bool := do
  let .inductInfo info ← getConstInfo relation | return false
  let mut counts := #[0, 0, 0, 0, 0]
  for name in info.ctors do
    let result ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments relation goal | return none
      let env := goal.getAppArgs[1]!
      if ← zeroSchedule args then return some 0
      let mut recurs := #[]
      let mut raw := #[]
      let mut nested := #[]
      let mut power := #[]
      for field in fields do
        let type ← inferType field
        if type.getAppFn.isConstOf fpInverseEnclosing then nested := nested.push type
        if type.getAppFn.isConstOf fpPowSailPath then power := power.push type
        if let some arg ← scheduleArguments relation type then
          unless ← isDefEq type.getAppArgs[1]! env do return none
          recurs := recurs.push arg
        if let some arg ← scheduleArguments officialSchedule type then raw := raw.push arg
      if recurs.size == 2 && raw.isEmpty && nested.isEmpty && power.isEmpty then
        let one := recurs[0]!
        let other := recurs[1]!
        let joined ← mkAppM `List.append #[one[4]!, other[4]!]
        let length ← mkAppM `List.length #[one[4]!]
        let atTail ← mkAppM `HAdd.hAdd #[args[1]!, length]
        unless (← isDefEq one[0]! args[0]!) && (← isDefEq other[0]! args[0]!) &&
          (← isDefEq one[1]! args[1]!) && (← isDefEq atTail other[1]!) &&
          (← isDefEq one[2]! args[2]!) && (← isDefEq one[3]! args[3]!) &&
          (← isDefEq one[5]! other[2]!) && (← isDefEq one[6]! other[3]!) &&
          (← isDefEq other[5]! args[5]!) && (← isDefEq other[6]! args[6]!) &&
          (← isDefEq joined args[4]!) do return none
        return some 3
      unless recurs.isEmpty do return none
      if raw.size == 1 && nested.isEmpty && power.isEmpty then
        let segment := raw[0]!
        unless ← isDefEq segment[0]! env do return none
        for i in [1:7] do
          unless ← isDefEq segment[i]! args[i]! do return none
        return some 1
      if raw.isEmpty && nested.size == 1 && power.isEmpty then
        let child := nested[0]!
        let call := child.getAppArgs
        unless call.size == 9 && (← isDefEq call[1]! env) do return none
        let linked := mkApp (mkConst `Crypto.BlsFp2Sqrt.RISCV64.inverseAt) args[0]!
        unless ← withReducible (isDefEq call[2]! linked) do return none
        for i in [1:7] do
          unless ← isDefEq call[i + 2]! args[i]! do return none
        unless ← inverseRetirementChecked child do return none
        return some 2
      if raw.isEmpty && nested.isEmpty && power.size == 1 then
        let child := power[0]!
        let call := child.getAppArgs
        unless call.size == 8 && (← isDefEq call[1]! env) do return none
        for i in [1:7] do
          unless ← isDefEq call[i + 1]! args[i]! do return none
        unless ← Crypto.SailClaimAudit.officialCompositionChecked fpPowSailPath 2 do return none
        return some 4
      return none
    let some index := result | return false
    counts := counts.modify index (· + 1)
  return counts == #[1, 1, 1, 1, 1]


/-- Count the audited mixed schedule only in positive conclusions. An
execution used as a premise does not certify retirement. -/
private partial def executionConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if goal.getAppFn.isConstOf fp2SqrtSailPath then
    return if ← sqrtCompositionChecked fp2SqrtSailPath then 1 else 0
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

end Crypto.BlsFp2Sqrt.SailClaimAudit
