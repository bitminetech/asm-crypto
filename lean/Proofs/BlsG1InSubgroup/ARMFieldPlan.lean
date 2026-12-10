import Proofs.BlsG1InSubgroup.ARMFieldValues
import Proofs.BlsG1InSubgroup.ARMFieldAlignment

set_option maxRecDepth 17000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

structure FieldPlanContext (base : Word) (initial s : State) : Prop where
  position : s.sp = initial.sp - 432#64
  source : s.readReg64 .x19 = initial.readReg64 .x0
  loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem
  memory : FieldMemory base initial s
  mulResources : FieldMul.Resources base initial s
  addResources : FieldAdd.Resources base initial s
  stackAligned : s.spAligned = true
  inputAligned : (s.readReg64 .x19).toNat % 8 = 0
  betaAligned : (betaLiteral base).base.toNat % 8 = 0
  codeAligned : base.toNat % 4 = 0

theorem FieldPlanContext.after {base : Word} {step : FieldStep} {site : Nat}
    {initial s t : State} {events} (ctx : FieldPlanContext base initial s)
    (member : (step, site) ∈ xCalls ++ yCalls) (result : FieldStageResult step site base s t)
    (path : LinkedExecution (wrapperImageAt base) s events t) :
    FieldPlanContext base initial t := by
  have frame (a : Word) (h : ¬ (fullStack initial).Contains a) :=
    result.outside_working member ctx.position ctx.memory.stackValid a (fun inside => h
      (working_inside ctx.memory.stackValid a inside))
  refine ⟨result.sp.trans ctx.position, result.input.trans ctx.source,
    path.keeps_code ctx.loaded, ctx.memory.after path, ctx.mulResources.after path frame,
    ctx.addResources.after path frame, ?_, ?_, ctx.betaAligned, ctx.codeAligned⟩
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [result.sp]
    exact ctx.stackAligned
  · rw [result.input]
    exact ctx.inputAligned

theorem FieldPlanContext.inputs {base : Word} {step : FieldStep} {site : Nat}
    {initial s : State} {values : Values} {a b : Fp} (ctx : FieldPlanContext base initial s)
    (member : (step, site) ∈ xCalls ++ yCalls) (data : Realizes base s values)
    (left : values step.left = some a) (right : values step.right = some b)
    (pc : s.pc = base + BitVec.ofNat 64 (site - 12)) (live : s.status = .Running) :
    FieldStageInputs step site base initial s := by
  obtain ⟨leftSlot, rightSlot, _⟩ := step_slots member
  refine ⟨pc, live, ctx.position, ctx.source, ctx.loaded, ctx.memory,
    fun _ => ctx.mulResources, fun _ => ctx.addResources, ?_, ?_, ?_⟩
  · exact field_alignment member (enter_field member pc) ctx.stackAligned ctx.inputAligned ctx.betaAligned ctx.codeAligned
  · rw [data _ leftSlot _ left]; exact a.lt
  · rw [data _ rightSlot _ right]; exact b.lt

def contiguous (plan : List (FieldStep × Nat)) (start finish : Nat) : Prop :=
  match plan with
  | [] => start = finish
  | (_, site) :: rest => site = start + 12 ∧ contiguous rest (site + 4) finish

def fieldPlanCount (plan : List (FieldStep × Nat)) : Nat :=
  match plan with
  | [] => 0
  | (step, _) :: rest => (if step.add then 43 else 460) + fieldPlanCount rest

structure FieldPlanResult (base : Word) (finish : Nat) (v : Values) (initial s t : State) : Prop where
  ready : FieldPlanContext base initial t
  values : Realizes base t v
  pc : t.pc = base + BitVec.ofNat 64 finish
  sp : t.sp = s.sp
  live : t.status = .Running
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  guard : t.readReg64 .x22 = s.readReg64 .x22
  frame : ∀ p, ¬ (workingStack initial).Contains p → t.mem.cells p = s.mem.cells p

private theorem plan_nil {base : Word} {initial s : State} {finish : Nat} {values : Values}
    (ctx : FieldPlanContext base initial s) (data : Realizes base s values)
    (pc : s.pc = base + BitVec.ofNat 64 finish) (live : s.status = .Running) :
    FieldPlanResult base finish values initial s s :=
  ⟨ctx, data, pc, rfl, live, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem plan_cons {base : Word} {initial s t out : State} {step : FieldStep} {site finish : Nat}
    {values : Values} (ctx : FieldPlanContext base initial s)
    (member : (step, site) ∈ xCalls ++ yCalls) (stage : FieldStageResult step site base s t)
    (rest : FieldPlanResult base finish values initial t out) :
    FieldPlanResult base finish values initial s out :=
  ⟨rest.ready, rest.values, rest.pc, rest.sp.trans stage.sp, rest.live,
    rest.input.trans stage.input, rest.output.trans stage.output,
    rest.infinity.trans stage.infinity, rest.guard.trans stage.guard,
    fun a h => (rest.frame a h).trans (stage.outside_working member ctx.position ctx.memory.stackValid a h)⟩

theorem paired_field_plan {base : Word} {initialS initialT s t : State}
    {valuesS valuesT resultS resultT : Values} (plan : List (FieldStep × Nat)) {start finish : Nat}
    (member : ∀ step ∈ plan, step ∈ xCalls ++ yCalls) (positions : contiguous plan start finish)
    (evalS : evaluate plan valuesS = some resultS) (evalT : evaluate plan valuesT = some resultT)
    (ctxS : FieldPlanContext base initialS s) (ctxT : FieldPlanContext base initialT t)
    (dataS : Realizes base s valuesS) (dataT : Realizes base t valuesT)
    (pcS : s.pc = base + BitVec.ofNat 64 start) (pcT : t.pc = base + BitVec.ofNat 64 start)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ outS outT events, events.length = fieldPlanCount plan ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      FieldPlanResult base finish resultS initialS s outS ∧
      FieldPlanResult base finish resultT initialT t outT := by
  induction plan generalizing start s t valuesS valuesT with
  | nil =>
    have sameS : valuesS = resultS := Option.some.inj evalS
    have sameT : valuesT = resultT := Option.some.inj evalT
    have endS : s.pc = base + BitVec.ofNat 64 finish := positions ▸ pcS
    have endT : t.pc = base + BitVec.ofNat 64 finish := positions ▸ pcT
    exact ⟨s, t, [], rfl, .nil _ liveS, .nil _ liveT,
      plan_nil ctxS (sameS ▸ dataS) endS liveS, plan_nil ctxT (sameT ▸ dataT) endT liveT⟩
  | cons head tail ih =>
    obtain ⟨step, site⟩ := head
    have included := member (step, site) (by simp)
    have atS : s.pc = base + BitVec.ofNat 64 (site - 12) := by rw [positions.1, Nat.add_sub_cancel]; exact pcS
    have atT : t.pc = base + BitVec.ofNat 64 (site - 12) := by rw [positions.1, Nat.add_sub_cancel]; exact pcT
    cases lS : valuesS step.left with
    | none => simp [evaluate, lS] at evalS
    | some aS =>
      cases rS : valuesS step.right with
      | none => simp [evaluate, lS, rS] at evalS
      | some bS =>
        cases lT : valuesT step.left with
        | none => simp [evaluate, lT] at evalT
        | some aT =>
          cases rT : valuesT step.right with
          | none => simp [evaluate, lT, rT] at evalT
          | some bT =>
            have tailS : evaluate tail (setValue valuesS step.result (step.field aS bS)) = some resultS := by
              simpa [evaluate, lS, rS, FieldStep.field] using evalS
            have tailT : evaluate tail (setValue valuesT step.result (step.field aT bT)) = some resultT := by
              simpa [evaluate, lT, rT, FieldStep.field] using evalT
            obtain ⟨midS, midT, first, length, startS, startT, stepS, stepT⟩ :=
              paired_field_stage included (ctxS.inputs included dataS lS rS atS liveS)
                (ctxT.inputs included dataT lT rT atT liveT) sp src
            have knownS := stored_field_stage ctxS.position ctxS.source ctxS.memory included stepS dataS lS rS
            have knownT := stored_field_stage ctxT.position ctxT.source ctxT.memory included stepT dataT lT rT
            obtain ⟨outS, outT, last, lastLength, restS, restT, doneS, doneT⟩ :=
              ih (fun el hit => member el (List.mem_cons_of_mem _ hit)) positions.2
                tailS tailT (ctxS.after included stepS startS) (ctxT.after included stepT startT)
                knownS knownT stepS.pc stepT.pc stepS.status stepT.status
                (stepS.sp.trans (sp.trans stepT.sp.symm)) (stepS.input.trans (src.trans stepT.input.symm))
            refine ⟨outS, outT, first ++ last, ?_, startS.append restS, startT.append restT,
              plan_cons ctxS included stepS doneS, plan_cons ctxT included stepT doneT⟩
            rw [List.length_append, length, lastLength]
            rfl

end Crypto.BlsG1InSubgroup.ARM64
