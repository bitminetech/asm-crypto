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

private def fp12SailPath := `Crypto.BlsFp12Frobenius.RISCV64.SailPath
private def fp12SailRun := `Crypto.BlsFp12Frobenius.RISCV64.SailRun
private def fpPowSailPath := `Crypto.BlsFpPow.RISCV64.SailPath
private def fpPowStandardSailPath := `Crypto.BlsFpPow.RISCV64.Standard.SailPath
private def cyclotomicPowSailPath := `Crypto.BlsFp12CyclotomicPow.RISCV64.SailPath
private def g1UncompressSailPath := `Crypto.BlsG1Uncompress.RISCV64.SailReplay
private def g1SubgroupSailPath := `Crypto.BlsG1InSubgroup.RISCV64.MixedRun
private def g1DecodeSailPath := `Crypto.BlsG1Decode.RISCV64.NativeRun
private def keyValidatePointSailPath := `Crypto.BlsKeyValidatePoint.RISCV64.NativeRun
private def officialSchedule := `Crypto.RISCV64.SailPort.OpSchedule

private def scheduleArguments (relation : Name) (goal : Expr) : MetaM (Option (Array Expr)) := do
  let goal ← whnf goal
  let args := goal.getAppArgs
  if goal.getAppFn.isConstOf relation && args.size ≥ 7 then
    return some (args.extract (args.size - 7) args.size)
  return none

private def constructorFields (fields : Array Expr) (relation : Name) : MetaM (Array (Array Expr)) := do
  let mut found := #[]
  for field in fields do
    if let some args ← scheduleArguments relation (← inferType field) then
      found := found.push args
  return found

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

private def scalarScheduleChecked (relation : Name) : MetaM Bool := do
  let .inductInfo info ← getConstInfo relation | return false
  let mut empty := 0
  let mut step := 0
  for name in info.ctors do
    let passes ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments relation goal | return none
      if ← zeroSchedule args then return some false
      let recurs ← constructorFields fields relation
      unless recurs.size == 1 do return none
      let tail := recurs[0]!
      unless (← isDefEq args[0]! tail[0]!) && (← isDefEq args[5]! tail[5]!) &&
          (← isDefEq args[6]! tail[6]!) do return none
      for field in fields do
        if ← retirementBetween field args[2]! tail[2]! then return some true
      return none
    match passes with
    | some false => empty := empty + 1
    | some true => step := step + 1
    | none => return false
  return empty == 1 && step == 1

/-- Audit a concatenated RV64 schedule through the declared constructor
premises. An empty branch may only keep the same machine and CPU with an
empty trace. Each other branch must connect an official schedule, or a
checked scalar retirement schedule, to its recursive continuation. -/
private def checkComposedSchedule (relation : Name) (scalar : Option Name) (officialCount : Nat)
    (additional : Array Name := #[]) : MetaM Bool := do
  if let some scalar := scalar then
    unless ← scalarScheduleChecked scalar do return false
  let .inductInfo info ← getConstInfo relation | return false
  let mut empty := 0
  let mut scalarSegments := 0
  let mut officialSegments := 0
  for name in info.ctors do
    let passes ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments relation goal | return none
      if ← zeroSchedule args then return some 0
      let recurs ← constructorFields fields relation
      unless recurs.size == 1 do return none
      let continuation := recurs[0]!
      let scalarHeads ← match scalar with
        | some scalar => constructorFields fields scalar
        | none => pure #[]
      let mut officialHeads ← constructorFields fields officialSchedule
      for verified in additional do
        officialHeads := officialHeads ++ (← constructorFields fields verified)
      let heads := scalarHeads ++ officialHeads
      unless heads.size == 1 do return none
      let head := heads[0]!
      unless (← isDefEq args[0]! head[0]!) && (← isDefEq args[0]! continuation[0]!) &&
          (← isDefEq args[1]! head[1]!) && (← isDefEq args[2]! head[2]!) &&
          (← isDefEq args[3]! head[3]!) && (← isDefEq head[5]! continuation[2]!) &&
          (← isDefEq head[6]! continuation[3]!) && (← isDefEq args[5]! continuation[5]!) &&
          (← isDefEq args[6]! continuation[6]!) do return none
      let length ← mkAppM `List.length #[head[4]!]
      let nextTick ← mkAppM `HAdd.hAdd #[args[1]!, length]
      unless ← isDefEq nextTick continuation[1]! do return none
      if scalar.isNone then
        let joined ← mkAppM `List.append #[head[4]!, continuation[4]!]
        unless ← isDefEq args[4]! joined do return none
      return some (if scalarHeads.size == 1 then 1 else 2)
    match passes with
    | some 0 => empty := empty + 1
    | some 1 => scalarSegments := scalarSegments + 1
    | some 2 => officialSegments := officialSegments + 1
    | _ => return false
  return empty == 1 && scalarSegments == (if scalar.isSome then 1 else 0) && officialSegments == officialCount

def composedScheduleChecked (relation scalar : Name) : MetaM Bool :=
  checkComposedSchedule relation (some scalar) 2

def officialCompositionChecked (relation : Name) (segments : Nat) : MetaM Bool :=
  checkComposedSchedule relation none segments

private def kzgWrapper := `Crypto.KzgValidateG1.RISCV64.WrapperRun
private def kzgStep := `Crypto.KzgValidateG1.RISCV64.ScheduledStep
private def kzgExecution := `Crypto.KzgValidateG1.RISCV64.Execution

private def sameArguments (a b : Array Expr) : MetaM Bool := do
  unless a.size == b.size do return false
  for i in [:a.size] do
    unless ← isDefEq a[i]! b[i]! do return false
  return true

private def xmdSchedule := `Crypto.BlsXmd.RISCV64.Schedule

/-- Every leaf carries either an instruction schedule or a successful Sail
SHA call. Check both states, the clock and the observations at each join. -/
private def xmdScheduleChecked : MetaM Bool := do
  let .inductInfo info ← getConstInfo xmdSchedule | return false
  let [scalar, sha, join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo scalar).type (fun fields goal => do
    let some args ← scheduleArguments xmdSchedule goal | return false
    let #[ran] ← constructorFields fields officialSchedule | return false
    sameArguments args ran) do return false
  unless ← forallTelescopeReducing (← getConstInfo sha).type (fun fields goal => do
    let some args ← scheduleArguments xmdSchedule goal | return false
    let eq ← whnf (← inferType fields.back!)
    unless eq.isAppOfArity `Eq 3 do return false
    let run := eq.getAppArgs[1]!
    let result := eq.getAppArgs[2]!
    unless run.isAppOfArity `Crypto.RISCV64.SailPort.runScheduled 7 &&
        result.isAppOfArity `Option.some 2 do return false
    let fuel ← mkAppM `List.length #[args[4]!]
    let input := run.getAppArgs
    unless ← sameArguments #[input[1]!, input[3]!, input[4]!, input[5]!, input[6]!]
      #[args[0]!, args[1]!, args[2]!, args[3]!, fuel] do return false
    let mut tail := result.appArg!
    let trace ← mkAppM `List.flatten #[args[4]!]
    for expected in #[args[5]!, args[6]!, trace] do
      unless tail.isAppOfArity `Prod.mk 4 && (← isDefEq tail.getAppArgs[2]! expected) do return false
      tail := tail.appArg!
    return true) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some args ← scheduleArguments xmdSchedule goal | return false
    let #[left, right] ← constructorFields fields xmdSchedule | return false
    let length ← mkAppM `List.length #[left[4]!]
    let next ← mkAppM `HAdd.hAdd #[args[1]!, length]
    let trace ← mkAppM `List.append #[left[4]!, right[4]!]
    return (← sameArguments left #[args[0]!, args[1]!, args[2]!, args[3]!, left[4]!, right[2]!, right[3]!]) &&
      (← sameArguments right #[args[0]!, next, left[5]!, left[6]!, right[4]!, args[5]!, args[6]!]) &&
      (← isDefEq args[4]! trace)

def kzgExecutionChecked : MetaM Bool := do
  unless ← officialCompositionChecked keyValidatePointSailPath 1 do return false
  let .inductInfo wrapper ← getConstInfo kzgWrapper | return false
  let .inductInfo outer ← getConstInfo kzgExecution | return false
  let [nil, cons] := wrapper.ctors | return false
  let [plain, called] := outer.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo nil).type (fun _ goal => do
    let some args ← scheduleArguments kzgWrapper goal | return false
    zeroSchedule args) do return false
  unless ← forallTelescopeReducing (← getConstInfo cons).type (fun fields goal => do
    let some args ← scheduleArguments kzgWrapper goal | return false
    let #[tail] ← constructorFields fields kzgWrapper | return false
    let inst := fields[fields.size - 2]!
    let some step ← scheduleArguments kzgStep (← inferType inst) | return false
    let stepApp ← whnf (← inferType inst)
    let stepEnv := stepApp.getAppArgs[1]!
    let next ← mkAppM `HAdd.hAdd #[args[1]!, mkNatLit 1]
    let trace ← mkAppM `List.cons #[step[4]!, tail[4]!]
    unless ← sameArguments args #[stepEnv, step[1]!, step[2]!, step[3]!, trace, tail[5]!, tail[6]!] do
      return false
    unless ← sameArguments tail #[stepEnv, next, step[5]!, step[6]!, tail[4]!, args[5]!, args[6]!] do
      return false
    let projected ← mkAppM `Crypto.KzgValidateG1.RISCV64.ScheduledStep.projected #[inst]
    let projectedType ← whnf (← inferType projected)
    unless projectedType.isAppOfArity `Exists 2 do return false
    let packed := projectedType.getAppArgs
    withLocalDeclD `ast packed[0]! fun ast => do
      let conjunction ← whnf (mkApp packed[1]! ast)
      unless conjunction.isAppOfArity `And 2 do return false
      withLocalDeclD `retired conjunction.getAppArgs[1]! fun retired =>
        retirementBetween retired args[2]! tail[2]!) do return false
  unless ← forallTelescopeReducing (← getConstInfo plain).type (fun fields goal => do
    let some args ← scheduleArguments kzgExecution goal | return false
    let #[run] ← constructorFields fields kzgWrapper | return false
    sameArguments args run) do return false
  forallTelescopeReducing (← getConstInfo called).type fun fields goal => do
    let some args ← scheduleArguments kzgExecution goal | return false
    let #[first,last] ← constructorFields fields kzgWrapper | return false
    let #[child] ← constructorFields fields keyValidatePointSailPath | return false
    let before ← mkAppM `List.length #[first[4]!]
    let childTick ← mkAppM `HAdd.hAdd #[args[1]!, before]
    let inside ← mkAppM `List.length #[child[4]!]
    let lastTick ← mkAppM `HAdd.hAdd #[childTick, inside]
    let trace ← mkAppM `List.map #[mkConst `Crypto.KzgValidateG1.RISCV64.Event.baseline, child[4]!]
    let joined ← mkAppM `List.append #[first[4]!, trace]
    let whole ← mkAppM `List.append #[joined, last[4]!]
    return (← sameArguments first #[args[0]!, args[1]!, args[2]!, args[3]!, first[4]!, child[2]!, child[3]!]) &&
      (← sameArguments child #[args[0]!, childTick, first[5]!, first[6]!, child[4]!, last[2]!, last[3]!]) &&
      (← sameArguments last #[args[0]!, lastTick, child[5]!, child[6]!, last[4]!, args[5]!, args[6]!]) &&
      (← isDefEq args[4]! whole)

private def publicKeySailStage := `Crypto.Ed25519.PublicKey.RISCV64.Qualified.Stage

private def publicKeyStageChecked : MetaM Bool := do
  let .inductInfo info ← getConstInfo publicKeySailStage | return false
  unless info.ctors.length == 1 do return false
  forallTelescopeReducing (← getConstInfo info.ctors.head!).type fun fields goal => do
    unless goal.getAppFn.isConstOf publicKeySailStage do return false
    let args := goal.getAppArgs
    let schedules ← constructorFields fields officialSchedule
    unless args.size == 7 && schedules.size == 1 do return false
    let ran := schedules[0]!
    let sourceMachine ← mkAppM `Crypto.Ed25519.PublicKey.RISCV64.Qualified.Call.machine #[args[1]!]
    let sourceCPU ← mkAppM `Crypto.Ed25519.PublicKey.RISCV64.Qualified.Call.cpu #[args[1]!]
    let schedule ← mkAppM `Crypto.Ed25519.PublicKey.RISCV64.Qualified.Environment.schedule #[args[2]!]
    return (← isDefEq ran[0]! schedule) && (← isDefEq ran[1]! args[3]!) &&
      (← isDefEq ran[2]! sourceMachine) && (← isDefEq ran[3]! sourceCPU) &&
      (← isDefEq ran[4]! args[4]!) && (← isDefEq ran[5]! args[5]!) &&
      (← isDefEq ran[6]! args[6]!)

private def cofactorRetirement := `Crypto.BlsClearCofactor.RISCV64.Retirement

/-- In addition to scalar retirement, require one event row and exactly
one environment tick per successful instruction, including nested calls. -/
private def cofactorRetirementChecked : MetaM Bool := do
  unless ← scalarScheduleChecked cofactorRetirement do return false
  let .inductInfo info ← getConstInfo cofactorRetirement | return false
  for name in info.ctors do
    let ok ← forallTelescopeReducing (← getConstInfo name).type fun fields goal => do
      let some args ← scheduleArguments cofactorRetirement goal | return false
      if ← zeroSchedule args then return true
      let #[tail] ← constructorFields fields cofactorRetirement | return false
      let trace ← whnf args[4]!
      unless trace.isAppOfArity `List.cons 3 do return false
      let tick ← mkAppM `Nat.succ #[args[1]!]
      unless (← isDefEq tick tail[1]!) && (← isDefEq trace.getAppArgs.back! tail[4]!) do
        return false
      let advance ← mkAppM `Crypto.RISCV64.MemorySchedule.advance #[args[0]!, args[1]!, args[3]!]
      for field in fields do
        if ← retirementBetween field args[2]! tail[2]! then
          let eq ← whnf (← inferType field)
          let ram := eq.getAppArgs[1]!.getAppArgs[4]!
          let result := eq.getAppArgs[2]!.getAppArgs
          return result[result.size - 2]!.getAppFn.isConstOf `Option.some &&
            (← isDefEq ram.getAppArgs[1]! advance)
      return false
    unless ok do return false
  return true

private def hashPointSchedule := `Crypto.BlsHashToG2Point.RISCV64.Stages.Scheduled

/-- The hash-to-point schedule retains serial CPU states alongside the live
Sail execution. Require the exact live endpoints and clock in every leaf,
and both pairs of CPU states at the join. -/
def hashPointScheduleChecked : MetaM Bool := do
  unless ← cofactorRetirementChecked do return false
  unless ← xmdScheduleChecked do return false
  let .inductInfo info ← getConstInfo hashPointSchedule | return false
  let [regular, iso, clear, hash, join] := info.ctors | return false
  for (ctor, relation) in [(regular, cofactorRetirement), (iso, cofactorRetirement),
      (clear, cofactorRetirement), (hash, xmdSchedule)] do
    unless ← forallTelescopeReducing (← getConstInfo ctor).type (fun fields goal => do
      unless goal.isAppOfArity hashPointSchedule 10 do return false
      let #[path] ← constructorFields fields relation | return false
      let a := goal.getAppArgs
      let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
      sameArguments path #[env, a[2]!, a[3]!, a[5]!, a[6]!, a[7]!, a[9]!]) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    unless goal.isAppOfArity hashPointSchedule 10 do return false
    let mut parts := #[]
    for field in fields do
      let ty ← whnf (← inferType field)
      if ty.isAppOfArity hashPointSchedule 10 then parts := parts.push ty.getAppArgs
    let #[left, right] := parts | return false
    let a := goal.getAppArgs
    let length ← mkAppM `List.length #[left[6]!]
    let next ← mkAppM `HAdd.hAdd #[a[2]!, length]
    let trace ← mkAppM `List.append #[left[6]!, right[6]!]
    return (← sameArguments left #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!,
      left[6]!, right[3]!, right[4]!, right[5]!]) &&
      (← sameArguments right #[a[0]!, a[1]!, next, left[7]!, left[8]!, left[9]!,
        right[6]!, a[7]!, a[8]!, a[9]!]) && (← isDefEq a[6]! trace)

private def hashG2Schedule := `Crypto.BlsHashToG2.RISCV64.Stages.Scheduled

/-- Hash-to-G2 retains the worker's complete serial and live state at core
steps. The affine path must retire from the same live clock and endpoints. -/
private def hashG2ScheduleChecked : MetaM Bool := do
  unless ← hashPointScheduleChecked do return false
  let .inductInfo info ← getConstInfo hashG2Schedule | return false
  let [core, affine, join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo core).type (fun fields goal => do
    unless goal.isAppOfArity hashG2Schedule 10 do return false
    let mut paths := #[]
    for field in fields do
      let ty ← whnf (← inferType field)
      if ty.isAppOfArity hashPointSchedule 10 then paths := paths.push ty.getAppArgs
    let #[source] := paths | return false
    sameArguments source goal.getAppArgs) do return false
  unless ← forallTelescopeReducing (← getConstInfo affine).type (fun fields goal => do
    unless goal.isAppOfArity hashG2Schedule 10 do return false
    let #[path] ← constructorFields fields cofactorRetirement | return false
    let a := goal.getAppArgs
    let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
    sameArguments path #[env, a[2]!, a[3]!, a[5]!, a[6]!, a[7]!, a[9]!]) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    unless goal.isAppOfArity hashG2Schedule 10 do return false
    let mut parts := #[]
    for field in fields do
      let ty ← whnf (← inferType field)
      if ty.isAppOfArity hashG2Schedule 10 then parts := parts.push ty.getAppArgs
    let #[left, right] := parts | return false
    let a := goal.getAppArgs
    let length ← mkAppM `List.length #[left[6]!]
    let next ← mkAppM `HAdd.hAdd #[a[2]!, length]
    let trace ← mkAppM `List.append #[left[6]!, right[6]!]
    return (← sameArguments left #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!,
      left[6]!, right[3]!, right[4]!, right[5]!]) &&
      (← sameArguments right #[a[0]!, a[1]!, next, left[7]!, left[8]!, left[9]!,
        right[6]!, a[7]!, a[8]!, a[9]!]) && (← isDefEq a[6]! trace)

private def signSchedule := `Crypto.BlsSign.RISCV64.Stages.Scheduled

/-- The signing worker retains the complete point schedule. Its scalar
multiplication retires on that same board and clock. -/
private def signScheduleChecked : MetaM Bool := do
  unless ← hashPointScheduleChecked do return false
  let .inductInfo info ← getConstInfo signSchedule | return false
  let [core, multiply, join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo core).type (fun fields goal => do
    unless goal.isAppOfArity signSchedule 10 do return false
    let mut paths := #[]
    for field in fields do
      let ty ← whnf (← inferType field)
      if ty.isAppOfArity hashPointSchedule 10 then paths := paths.push ty.getAppArgs
    let #[source] := paths | return false
    sameArguments source goal.getAppArgs) do return false
  unless ← forallTelescopeReducing (← getConstInfo multiply).type (fun fields goal => do
    unless goal.isAppOfArity signSchedule 10 do return false
    let #[path] ← constructorFields fields cofactorRetirement | return false
    let a := goal.getAppArgs
    let env ← mkAppM `Crypto.BlsClearCofactor.RISCV64.Ambient.schedule #[a[1]!]
    sameArguments path #[env, a[2]!, a[3]!, a[5]!, a[6]!, a[7]!, a[9]!]) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    unless goal.isAppOfArity signSchedule 10 do return false
    let mut parts := #[]
    for field in fields do
      let ty ← whnf (← inferType field)
      if ty.isAppOfArity signSchedule 10 then parts := parts.push ty.getAppArgs
    let #[left, right] := parts | return false
    let a := goal.getAppArgs
    let length ← mkAppM `List.length #[left[6]!]
    let next ← mkAppM `HAdd.hAdd #[a[2]!, length]
    let trace ← mkAppM `List.append #[left[6]!, right[6]!]
    return (← sameArguments left #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!,
      left[6]!, right[3]!, right[4]!, right[5]!]) &&
      (← sameArguments right #[a[0]!, a[1]!, next, left[7]!, left[8]!, left[9]!,
        right[6]!, a[7]!, a[8]!, a[9]!]) && (← isDefEq a[6]! trace)

private def millerPath := `Crypto.BlsMillerLoop.RISCV64.SailPath

/-- The wrapper and the four kinds of children use separate OpSchedule
instances. Both schedules must retire on the same board and clock. -/
private def millerPathChecked : MetaM Bool := do
  let .inductInfo info ← getConstInfo millerPath | return false
  let [empty, wrapper, child, join] := info.ctors | return false
  unless ← forallTelescopeReducing (← getConstInfo empty).type (fun _ goal => do
    let some args ← scheduleArguments millerPath goal | return false
    zeroSchedule args) do return false
  for leaf in [wrapper, child] do
    unless ← forallTelescopeReducing (← getConstInfo leaf).type (fun fields goal => do
      let some args ← scheduleArguments millerPath goal | return false
      let #[ran] ← constructorFields fields officialSchedule | return false
      sameArguments args ran) do return false
  forallTelescopeReducing (← getConstInfo join).type fun fields goal => do
    let some args ← scheduleArguments millerPath goal | return false
    let #[left, right] ← constructorFields fields millerPath | return false
    let length ← mkAppM `List.length #[left[4]!]
    let next ← mkAppM `HAdd.hAdd #[args[1]!, length]
    let trace ← mkAppM `List.append #[left[4]!, right[4]!]
    return (← sameArguments left #[args[0]!, args[1]!, args[2]!, args[3]!, left[4]!, right[2]!, right[3]!]) &&
      (← sameArguments right #[args[0]!, next, left[5]!, left[6]!, right[4]!, args[5]!, args[6]!]) &&
      (← isDefEq args[4]! trace)

/-- Only positive conclusions count. In particular, the type of a universal
binder may be an execution hypothesis and contributes no execution result. -/
private partial def executionConclusions (goal : Expr) (remaining : Nat) : MetaM Nat := do
  if remaining == 0 then return 0
  let goal ← whnf goal
  if scheduleRelations.any (fun name => goal.getAppFn.isConstOf name) then return 1
  if goal.getAppFn.isConstOf `Crypto.P256.Verify.RISCV64.SailPath then
    return if ← officialCompositionChecked `Crypto.P256.Verify.RISCV64.SailPath 3 then 1 else 0
  if goal.getAppFn.isConstOf `Crypto.P256.Sign.RISCV64.SailPath then
    return if ← checkComposedSchedule `Crypto.P256.Sign.RISCV64.SailPath none 4
      #[`Crypto.HMACSHA256.RISCV64.LinkedSailRun] then 1 else 0
  if goal.getAppFn.isConstOf `Crypto.Secp256k1.Verify.RISCV64.SailPath then
    return if ← officialCompositionChecked `Crypto.Secp256k1.Verify.RISCV64.SailPath 3 then 1 else 0
  if goal.getAppFn.isConstOf `Crypto.Secp256k1.Sign.RISCV64.SailPath then
    return if ← checkComposedSchedule `Crypto.Secp256k1.Sign.RISCV64.SailPath none 4
      #[`Crypto.HMACSHA256.RISCV64.LinkedSailRun] then 1 else 0
  if goal.getAppFn.isConstOf cofactorRetirement then
    return if ← cofactorRetirementChecked then 1 else 0
  if goal.getAppFn.isConstOf publicKeySailStage then
    return if ← publicKeyStageChecked then 1 else 0
  if goal.getAppFn.isConstOf fp12SailPath then
    return if ← composedScheduleChecked fp12SailPath fp12SailRun then 1 else 0
  if goal.getAppFn.isConstOf fpPowSailPath then
    return if ← officialCompositionChecked fpPowSailPath 2 then 1 else 0
  if goal.getAppFn.isConstOf fpPowStandardSailPath then
    return if ← officialCompositionChecked fpPowStandardSailPath 2 then 1 else 0
  if goal.getAppFn.isConstOf g1UncompressSailPath then
    unless ← officialCompositionChecked fpPowStandardSailPath 2 do return 0
    return if ← checkComposedSchedule g1UncompressSailPath none 3 #[fpPowStandardSailPath] then 1 else 0
  if goal.getAppFn.isConstOf g1SubgroupSailPath then
    return if ← officialCompositionChecked g1SubgroupSailPath 3 then 1 else 0
  if goal.getAppFn.isConstOf g1DecodeSailPath then
    return if ← officialCompositionChecked g1DecodeSailPath 1 then 1 else 0
  if goal.getAppFn.isConstOf keyValidatePointSailPath then
    return if ← officialCompositionChecked keyValidatePointSailPath 1 then 1 else 0
  if goal.getAppFn.isConstOf millerPath then
    return if ← millerPathChecked then 1 else 0
  if goal.getAppFn.isConstOf signSchedule then
    return if ← signScheduleChecked then 1 else 0
  if goal.getAppFn.isConstOf hashG2Schedule then
    return if ← hashG2ScheduleChecked then 1 else 0
  if goal.getAppFn.isConstOf hashPointSchedule then
    return if ← hashPointScheduleChecked then 1 else 0
  if goal.getAppFn.isConstOf xmdSchedule then
    return if ← xmdScheduleChecked then 1 else 0
  if goal.getAppFn.isConstOf kzgExecution then
    return if ← kzgExecutionChecked then 1 else 0
  if goal.getAppFn.isConstOf cyclotomicPowSailPath then
    return if ← officialCompositionChecked cyclotomicPowSailPath 3 then 1 else 0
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
    let requirements ←
      if conclusion.isAppOfArity `Crypto.Baseline.Stateless.Equal 1 then
        pure conclusion.appArg!
      else if conclusion.isAppOfArity `Crypto.Baseline.BorrowedState.Equal 1 then
        let native := mkApp (mkConst `Crypto.Baseline.BorrowedState.Requirements.native) conclusion.appArg!
        pure (mkApp (mkConst `Crypto.HMACSHA256.BorrowedNative.requirements) native)
      else
        throwError "{name}: expected a registered baseline equality claim"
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
