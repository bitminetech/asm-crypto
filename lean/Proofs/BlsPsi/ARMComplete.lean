import Proofs.BlsPsi.ARMThroughSelection

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readState)

structure WholeResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : readState out.mem (resultArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  outside : ∀ p, ¬(frame c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem final_result {base : Address} {c : Invocation base} {s t : State}
    (selected : ThroughSelection c s) (finished : Finished c s t) : WholeResult c t := by
  refine ⟨?_,finished.status,finished.pc,finished.abi,finished.live,?_⟩
  · rw [finished.memory]
    exact selected.value
  · intro p outsideStack outsideResult
    rw [finished.memory]
    exact selected.frame p outsideStack outsideResult

def instructionBound : Nat := coordinatesBound+13+202+9

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 17000 in
theorem complete_paired {base : Address} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ left right events, events.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu events left ∧ WholeResult c left ∧
      LinkedExecution (imageAt base) d.cpu events right ∧ WholeResult d right := by
  obtain ⟨l,r,coords,limit,walkL,left,walkR,right⟩ := through_coordinates c d same
  have accessL := normalize_access c walkL left.stack
  have accessR := normalize_access d walkR right.stack
  have normL := normalize_linked left.pc left.live (walkL.keeps_code (c.loaded .wrapper)) accessL
  have normR := normalize_linked right.pc right.live (walkR.keeps_code (d.loaded .wrapper)) accessR
  have sp : l.sp = r.sp := by rw [left.stack,right.stack,same.sp]
  rw [← sp] at normR
  have readyL := candidate_ready left accessL
  have readyR := candidate_ready right accessR
  have wholeL := walkL.append normL
  have wholeR := walkR.append normR
  obtain ⟨eventsL,publicL,selectL,foundL⟩ := selection_stage c wholeL readyL
  obtain ⟨eventsR,publicR,selectR,foundR⟩ := selection_stage d wholeR readyR
  have equal : eventsR = eventsL := by
    rw [publicL,publicR,readyL.pc,readyR.pc,readyL.stack,readyR.stack,same.sp,same.point,same.result]
  rw [equal] at selectR
  have headL := wholeL.append selectL
  have headR := wholeR.append selectR
  obtain ⟨endL,doneL⟩ := finish c headL foundL.exit
  obtain ⟨endR,doneR⟩ := finish d headR foundR.exit
  rw [foundR.exit.pc,foundR.exit.stack,← same.sp,← same.continuation,← foundL.exit.pc,← foundL.exit.stack] at endR
  have normLen : (normalizationEvents base l.sp).length = 13 := rfl
  have selectLen : eventsL.length = 202 := by rw [publicL]; rfl
  have leaveLen : (exitEvents (selection_tail (normalized l)).pc (selection_tail (normalized l)).sp
      (c.cpu.readReg64 .lr)).length = 9 := rfl
  refine ⟨_,_,_,?_,headL.append endL,final_result foundL doneL,headR.append endR,final_result foundR doneR⟩
  rw [List.length_append,List.length_append,List.length_append,normLen,selectLen,leaveLen]
  simp only [instructionBound]
  omega

end Crypto.BlsPsi.ARM64
