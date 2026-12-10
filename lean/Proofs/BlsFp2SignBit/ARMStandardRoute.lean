import Proofs.BlsFp2SignBit.ARMStandardSecond
import Proofs.BlsFp2SignBit.ARMStandardFinalGrants

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word decodedEvents)

variable {base : Word} {c : Invocation base}

structure Route (c : Invocation base) (a b d e : List InstructionObservation) (mid last : State) : Prop where
  first : LinkedExecution (imageAt base) c.cpu a (calledFirst c)
  firstGate : ChildPoint c false (calledFirst c)
  lower : LinkedExecution (imageAt base) (calledFirst c) b mid
  lowerResult : ComponentResult firstGate mid
  second : LinkedExecution (imageAt base) mid d (calledSecond base mid)
  secondGate : ChildPoint c true (calledSecond base mid)
  upper : LinkedExecution (imageAt base) (calledSecond base mid) e last
  upperResult : ComponentResult secondGate last
  firstCount : a.length = beforeFirst.length + 1
  secondCount : d.length = beforeSecond.length + 1
  firstObserves : a = decodedEvents beforeFirst c.cpu ++ [instructionObservation firstCall (readyFirst c.cpu)]
  secondObserves : d = decodedEvents beforeSecond mid ++ [instructionObservation secondCall (readySecond mid)]
  lowerTrace : ComponentTrace firstGate b
  upperTrace : ComponentTrace secondGate e

theorem Route.linked {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    LinkedExecution (imageAt base) c.cpu (a ++ b ++ d ++ e) last :=
  ((r.first.append r.lower).append r.second).append r.upper

theorem Route.stack {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.sp = c.cpu.sp - 112#64 := r.upperResult.abi.stack.trans r.secondGate.stack

theorem Route.target {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.readReg64 .x19 = c.cpu.readReg64 .x1 := by
  have same : last.readReg64 .x19 = (calledSecond base mid).readReg64 .x19 :=
    congrFun r.upperResult.abi.nonvolatile 1
  exact same.trans (second_saved_output r.lowerResult)

theorem Route.source {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.readReg64 .x20 = c.cpu.readReg64 .x0 := by
  have same : last.readReg64 .x20 = (calledSecond base mid).readReg64 .x20 :=
    congrFun r.upperResult.abi.nonvolatile 2
  exact same.trans (second_saved_input r.lowerResult)

theorem Route.resumes {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.pc = base + 60#64 := r.upperResult.returns.trans r.secondGate.link

theorem Route.saved {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last)
    (i : Fin 12) : last.mem.read64 (last.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
  have preservedLow := frame_word r.lowerResult i
  have preservedHigh := frame_word r.upperResult i
  rw [second_memory] at preservedHigh
  rw [r.stack, ← saved_frame_address, preservedHigh, preservedLow, first_memory, saved_frame_address, frameMem]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem Route.low_sign {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.mem.read64 (last.sp + 96#64) =
      Crypto.BlsFpSignBit.reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes := by
  have latest := low_retained r.upperResult
  have first := r.lowerResult.value
  rw [second_memory] at latest
  rw [coefficient_held r.first false] at first
  have position : (signSlot c.cpu false).base = c.cpu.sp - 112#64 + 96#64 := sign_slot_geometry _ false
  rw [r.stack, ← position, latest, first]

theorem Route.high_sign {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    last.mem.read64 (last.sp + 104#64) =
      Crypto.BlsFpSignBit.reference (readWords c.cpu.mem (coefficient c.cpu true).base).bytes := by
  have latest := r.upperResult.value
  rw [coefficient_held ((r.first.append r.lower).append r.second) true] at latest
  have position : (signSlot c.cpu true).base = c.cpu.sp - 112#64 + 104#64 := sign_slot_geometry _ true
  rw [r.stack, ← position, latest]

theorem Route.selects {a b d e : List InstructionObservation} {mid last : State} (r : Route c a b d e mid last) :
    signValue last = reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
      (readWords c.cpu.mem (coefficient c.cpu true).base).bytes := by
  apply selection_result _ _ _ _ r.low_sign r.high_sign c.lowCanonical c.highCanonical
  have position : (coefficient c.cpu true).base = c.cpu.readReg64 .x0 + 48#64 := coefficient_geometry _ true
  rw [r.source, ← position]
  exact coefficient_held r.linked true

theorem route_native (c : Invocation base) : ∃ a b d e mid last, Route c a b d e mid last := by
  obtain ⟨a, ca, oa, entry, g₁⟩ := first_native c
  obtain ⟨mid, b, lower, q₁, track₁⟩ := g₁.run_with_trace
  obtain ⟨d, cd, od, again, g₂⟩ := second_native q₁ (entry.append lower)
  obtain ⟨last, e, upper, q₂, track₂⟩ := g₂.run_with_trace
  exact ⟨a, b, d, e, mid, last, ⟨entry, g₁, lower, q₁, again, g₂, upper, q₂, ca, cd, oa, od, track₁, track₂⟩⟩

end Crypto.BlsFp2SignBit.ARM64.StandardCall
