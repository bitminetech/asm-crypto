import Proofs.BlsG1InSubgroup.ARMFieldStage

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)

structure FieldStageInputs (step : FieldStep) (site : Nat) (base : Word) (initial s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (site - 12)
  live : s.status = .Running
  position : s.sp = initial.sp - 432#64
  source : s.readReg64 .x19 = initial.readReg64 .x0
  loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem
  memory : FieldMemory base initial s
  mulResources : step.add = false → FieldMul.Resources base initial s
  addResources : step.add = true → FieldAdd.Resources base initial s
  align : FieldAlignment (fieldEntered step site s)
  leftBound : fieldValue s.mem (step.left.location base s) < modulus
  rightBound : fieldValue s.mem (step.right.location base s) < modulus

theorem paired_field_stage {base : Word} {step : FieldStep} {site : Nat}
    {initialS initialT s t : State} (member : (step, site) ∈ xCalls ++ yCalls)
    (a : FieldStageInputs step site base initialS s) (b : FieldStageInputs step site base initialT t)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ outS outT events, events.length = (if step.add then 43 else 460) ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      FieldStageResult step site base s outS ∧ FieldStageResult step site base t outT := by
  obtain ⟨introS, openingS, setupS, entryS⟩ := field_transfer member a.pc a.loaded a.live
  obtain ⟨introT, openingT, setupT, entryT⟩ := field_transfer member b.pc b.loaded b.live
  obtain ⟨sameOpening, registers⟩ := field_transfer_public member openingS openingT a.pc b.pc sp src
  have memS := field_memory member a.position a.source entryS a.memory
  have memT := field_memory member b.position b.source entryT b.memory
  let openingEvents := introS ++ [instructionObservation (fieldCall step site) (fieldPrepared step site s)]
  have prefixLength : openingEvents.length = 4 := by
    have count : (fieldArgs step site).length = 3 := by rfl
    simp only [openingEvents, List.length_append, List.length_cons, List.length_nil, openingS.event_count, count]
  cases mode : step.add
  · let childS := FieldMul.invocation entryS mode a.live memS (a.mulResources mode) a.align (by
      change fieldValue (fieldEntered step site s).mem ((fieldEntered step site s).readReg64 .x1) < modulus
      rw [entryS.mem, entryS.right]; exact a.rightBound)
    let childT := FieldMul.invocation entryT mode b.live memT (b.mulResources mode) b.align (by
      change fieldValue (fieldEntered step site t).mem ((fieldEntered step site t).readReg64 .x1) < modulus
      rw [entryT.mem, entryT.right]; exact b.rightBound)
    obtain ⟨body, length, runS, runT, resultS, resultT⟩ := FieldMul.paired childS childT registers
    refine ⟨_, _, openingEvents ++ body, ?_, setupS.append runS, (sameOpening ▸ setupT).append runT,
      FieldMul.stage_facts entryS mode childS rfl resultS, FieldMul.stage_facts entryT mode childT rfl resultT⟩
    rw [List.length_append, prefixLength, length]
    decide
  · let childS := FieldAdd.invocation entryS mode a.live memS (a.addResources mode) a.align (by
      change fieldValue (fieldEntered step site s).mem ((fieldEntered step site s).readReg64 .x0) < modulus
      rw [entryS.mem, entryS.left]; exact a.leftBound) (by
      change fieldValue (fieldEntered step site s).mem ((fieldEntered step site s).readReg64 .x1) < modulus
      rw [entryS.mem, entryS.right]; exact a.rightBound)
    let childT := FieldAdd.invocation entryT mode b.live memT (b.addResources mode) b.align (by
      change fieldValue (fieldEntered step site t).mem ((fieldEntered step site t).readReg64 .x0) < modulus
      rw [entryT.mem, entryT.left]; exact b.leftBound) (by
      change fieldValue (fieldEntered step site t).mem ((fieldEntered step site t).readReg64 .x1) < modulus
      rw [entryT.mem, entryT.right]; exact b.rightBound)
    obtain ⟨body, length, runS, runT, resultS, resultT⟩ := FieldAdd.paired childS childT registers
    refine ⟨_, _, openingEvents ++ body, ?_, setupS.append runS, (sameOpening ▸ setupT).append runT,
      FieldAdd.stage_facts entryS mode childS rfl resultS, FieldAdd.stage_facts entryT mode childT rfl resultT⟩
    rw [List.length_append, prefixLength, length]
    decide

end Crypto.BlsG1InSubgroup.ARM64
