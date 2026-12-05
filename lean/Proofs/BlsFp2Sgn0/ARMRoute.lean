import Proofs.BlsFp2Sgn0.ARMSecond

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFp2SignBit.ARM64 (BranchFields mark_call)
open EthLib.Base.ByteOrder (ofLE)

variable {base : Word} {c : Invocation base}

structure Route (c : Invocation base) (a b d e : List InstructionObservation) (mid last : State) : Prop where
  first : LinkedExecution (imageAt base) c.cpu a (calledFirst c)
  firstGate : ChildPoint c false (calledFirst c)
  lower : LinkedExecution (imageAt base) (calledFirst c) b mid
  lowerResult : ComponentResult firstGate mid
  second : LinkedExecution (imageAt base) mid d (calledSecond base mid)
  secondGate : ChildPoint c true (calledSecond base mid)
  secondFacts : SecondFacts c mid
  upper : LinkedExecution (imageAt base) (calledSecond base mid) e last
  upperResult : ComponentResult secondGate last
  firstCount : a.length = beforeFirst.length + 1
  secondCount : d.length = beforeSecond.length + 1
  firstObserves : a = decodedEvents beforeFirst c.cpu ++ [instructionObservation firstCall (readyFirst c.cpu)]
  secondObserves : d = decodedEvents beforeSecond mid ++ [instructionObservation secondCall (prepared mid)]
  lowerTrace : ComponentTrace firstGate b
  upperTrace : ComponentTrace secondGate e

variable {a b d e : List InstructionObservation} {mid last : State}

theorem Route.linked (r : Route c a b d e mid last) :
    LinkedExecution (imageAt base) c.cpu (a ++ b ++ d ++ e) last :=
  ((r.first.append r.lower).append r.second).append r.upper

theorem Route.stack (r : Route c a b d e mid last) : last.sp = c.cpu.sp - 144#64 :=
  r.upperResult.abi.stack.trans r.secondGate.stack

theorem Route.target (r : Route c a b d e mid last) : last.readReg64 .x19 = c.cpu.readReg64 .x0 :=
  (congrFun r.upperResult.abi.nonvolatile 1).trans r.secondFacts.retainedOutput

theorem Route.resumes (r : Route c a b d e mid last) : last.pc = base + 124#64 :=
  r.upperResult.returns.trans r.secondGate.link

theorem saved_valid (c : Invocation base) : (savedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 224 + 96 ≤ 320)

private theorem frame_word {upper : Bool} {s t : State} {g : ChildPoint c upper s}
    (q : ComponentResult g t) (i : Fin 12) :
    t.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  let p := (savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have inside : (savedFrame c.cpu).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (saved_valid c) _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega)
  apply q.frame
  rintro (stack | slot)
  · rw [g.stack_region] at stack
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 176 ≤ 224)
      (by decide : 224 + 96 ≤ 320) p ⟨stack, inside⟩
  · rw [g.output_region] at slot
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 176 + 48 ≤ 224)
      (by decide : 224 + 96 ≤ 320) p ⟨slot, inside⟩

theorem Route.saved (r : Route c a b d e mid last) (i : Fin 12) :
    last.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have fields : BranchFields (prepared mid) (base + 124#64) (canonicalBase base) := mark_call _ _ _
  have stack := r.lowerResult.abi.stack.trans r.firstGate.stack
  have ready := prepare_effect mid (aligned_stack c mid stack) (scratch_reads (r.first.append r.lower) stack)
  have unchanged : (calledSecond base mid).mem = mid.mem := fields.mem.trans ready.memory
  rw [frame_word r.upperResult, unchanged, frame_word r.lowerResult, first_memory, saved_address, frameMem]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem Route.value (r : Route c a b d e mid last) :
    last.readReg64 .x21 ||| (last.mem.read64 last.sp &&& last.readReg64 .x22) =
      reference (readWords c.cpu.mem (coefficient c.cpu false).base).bytes
        (readWords c.cpu.mem (coefficient c.cpu true).base).bytes := by
  have low := r.lowerResult.bytes
  have high := r.upperResult.bytes
  have midPos : mid.sp = (scratch c.cpu).base := (r.lowerResult.abi.stack.trans r.firstGate.stack).trans
    (scratch_address c.cpu).symm
  have highPos : last.sp = (scratch c.cpu).base := r.stack.trans (scratch_address c.cpu).symm
  have parity : last.readReg64 .x21 = parityBit (readWords mid.mem mid.sp) :=
    (congrFun r.upperResult.abi.nonvolatile 3).trans r.secondFacts.lowParity
  have zero : last.readReg64 .x22 = zeroBit (readWords mid.mem mid.sp) :=
    (congrFun r.upperResult.abi.nonvolatile 4).trans r.secondFacts.lowZero
  rw [coefficient_held r.first false, ← midPos] at low
  rw [coefficient_held ((r.first.append r.lower).append r.second) true, ← highPos] at high
  rw [parity, zero]
  change parityBit (readWords mid.mem mid.sp) |||
    ((readWords last.mem last.sp).w0 &&& zeroBit (readWords mid.mem mid.sp)) = _
  rw [combine, low, high, reference_normalized]
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.lowCanonical
  · exact (Crypto.BlsFpNeg.ofLE_words _).trans_lt c.highCanonical

theorem route_native (c : Invocation base) : ∃ a b d e mid last, Route c a b d e mid last := by
  obtain ⟨a, ca, oa, entry, g₁⟩ := first_native c
  obtain ⟨mid, b, lower, q₁, track₁⟩ := g₁.native
  obtain ⟨d, cd, od, again, g₂, prep⟩ := second_native q₁ (entry.append lower)
  obtain ⟨last, e, upper, q₂, track₂⟩ := g₂.native
  exact ⟨a, b, d, e, mid, last, ⟨entry, g₁, lower, q₁, again, g₂, prep, upper, q₂, ca, cd, oa, od, track₁, track₂⟩⟩

end Crypto.BlsFp2Sgn0.ARM64
