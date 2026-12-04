import Proofs.BlsFp6MulV.ARMChildResult

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree coefficients_disjoint)
open Crypto.BlsFp12Conjugate (Word copiedRegion copied_outside copyWords slice slice_valid slice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)

def afterHigh (s : Arm64.State) := Phase.high.run (afterChild s)
def afterMiddle (s : Arm64.State) := Phase.middle.run (afterHigh s)
def afterCopy (s : Arm64.State) := Phase.low.run (afterMiddle s)

structure Rotation (s : Arm64.State) : Prop where
  high : Phase.high.Effect (afterChild s) (afterHigh s)
  middle : Phase.middle.Effect (afterHigh s) (afterMiddle s)
  low : Phase.low.Effect (afterMiddle s) (afterCopy s)
  memory : (afterCopy s).mem = copyRotation (afterChild s).mem (output s) (input s) (temporary s)
  stack : (afterCopy s).sp = temporary s
  cursor : (afterCopy s).pc = s.pc + 220#64
  live : (afterCopy s).status = .Running

private theorem read_after_copy (m : Arm64.Memory) (out src addr : Word)
    (h : m.canRead addr 8 = true) : (copyWords m out src 12).canRead addr 8 = true :=
  writeWords_canRead _ _ _ _ _ _ h

private theorem write_after_copy (m : Arm64.Memory) (out src addr : Word)
    (h : m.canWrite addr 8 = true) : (copyWords m out src 12).canWrite addr 8 = true := by
  rw [copyWords, writeWords_canWrite]
  exact h

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] afterChild afterCopy afterHigh afterMiddle

theorem rotation_effect (s : Arm64.State) (b : Boundary s) {trace} (c : Child s trace) : Rotation s := by
  have highSource : Phase.high.source (afterChild s) = input s + 96#64 := congrArg (· + 96#64) c.src
  have highTarget : Phase.high.target (afterChild s) = output s + 192#64 := congrArg (· + 192#64) c.dst
  have high : Phase.high.Effect (afterChild s) (afterHigh s) := by
    rw [afterHigh]
    apply phase_effect
    · rw [highTarget]
      exact slice_valid (fullRegion (output s)) 192 96 b.outputValid (by change 192+96 ≤ 288; decide) (by decide)
    · rw [highSource]
      exact slice_valid (fullRegion (input s)) 96 96 b.inputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [highTarget, highSource]
      exact coefficients_disjoint b.outputValid b.inputValid b.shares 2 1 (by decide)
    · intro i; rw [highSource]; apply c.readable
      exact window_r b.readInput 96 _ (by have := i.isLt; change 96+8*i.val+8 ≤ 288; omega)
    · intro i; rw [highTarget]; apply c.writable
      exact window_w b.writeOutput 192 _ (by have := i.isLt; change 192+8*i.val+8 ≤ 288; omega)
  have middleSource : Phase.middle.source (afterHigh s) = input s := high.savedSrc.trans c.src
  have middleTarget : Phase.middle.target (afterHigh s) = output s + 96#64 :=
    congrArg (· + 96#64) (high.savedDst.trans c.dst)
  have middle : Phase.middle.Effect (afterHigh s) (afterMiddle s) := by
    rw [afterMiddle]
    apply phase_effect
    · rw [middleTarget]
      exact slice_valid (fullRegion (output s)) 96 96 b.outputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [middleSource]
      simpa [slice] using slice_valid (fullRegion (input s)) 0 96 b.inputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [middleTarget, middleSource]
      have h := coefficients_disjoint b.outputValid b.inputValid b.shares 1 0 (by decide)
      simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using h
    · intro i; rw [middleSource, high.memory]
      apply read_after_copy
      apply c.readable
      exact b.readInput _ (by have := i.isLt; change 8*i.val+8 ≤ 288; omega)
    · intro i; rw [middleTarget, high.memory]
      apply write_after_copy
      apply c.writable
      exact window_w b.writeOutput 96 _ (by have := i.isLt; change 96+8*i.val+8 ≤ 288; omega)
  have lowSource : Phase.low.source (afterMiddle s) = temporary s := (middle.stack.trans high.stack).trans c.sp
  have lowTarget : Phase.low.target (afterMiddle s) = output s := (middle.savedDst.trans high.savedDst).trans c.dst
  have low : Phase.low.Effect (afterMiddle s) (afterCopy s) := by
    rw [afterCopy]
    apply phase_effect
    · rw [lowTarget]
      simpa [slice] using slice_valid (fullRegion (output s)) 0 96 b.outputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [lowSource]
      change (fp2Region (temporary s)).Valid
      rw [← local_region]
      exact slice_valid _ 144 96 b.stackValid (by change 144+96 ≤ 336; decide) (by decide)
    · rw [lowTarget, lowSource]
      intro addr both
      have out : (slice (fullRegion (output s)) 0 96).Contains addr := by
        simpa [slice, copiedRegion, fullRegion] using both.1
      exact b.stackOutput addr ⟨local_inside s b addr both.2,
        slice_inside _ 0 96 b.outputValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩
    · intro i; rw [lowSource, middle.memory, high.memory]
      apply read_after_copy
      apply read_after_copy
      apply c.readable
      rw [← local_base]
      exact window_r b.readStack 144 _ (by have := i.isLt; change 144+8*i.val+8 ≤ 336; omega)
    · intro i; rw [lowTarget, middle.memory, high.memory]
      apply write_after_copy
      apply write_after_copy
      apply c.writable
      exact b.writeOutput _ (by have := i.isLt; change 8*i.val+8 ≤ 288; omega)
  refine ⟨high, middle, low, ?_, ((low.stack.trans middle.stack).trans high.stack).trans c.sp,
    ?_, ((low.live.trans middle.live).trans high.live).trans c.live⟩
  · rw [low.memory, middle.memory, high.memory, lowTarget, lowSource, middleTarget, middleSource, highTarget, highSource]
    rfl
  · rw [low.pc, middle.pc, high.pc, c.returns, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl

theorem rotated_words (s : Arm64.State) (b : Boundary s) {trace} (child : Child s trace) (r : Rotation s) :
    readFp6 (afterCopy s).mem (output s) = rotate (readFp6 s.mem (input s)) := by
  rw [r.memory, rotation_reads _ _ _ _ b.outputValid b.inputValid (by
    rw [← local_region]; exact slice_valid _ 144 96 b.stackValid (by change 144+96 ≤ 336; decide) (by decide))
    (fun addr h => b.stackOutput addr ⟨local_inside s b addr h.2, h.1⟩) b.shares, child.result]
  have same (off : Nat) (fits : off + 96 ≤ 288) :
      readFp2 (afterChild s).mem (input s + BitVec.ofNat 64 off) =
      readFp2 s.mem (input s + BitVec.ofNat 64 off) := by
    apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) off 96 b.inputValid fits (by decide))
    intro addr hit
    have away : ¬(stack s).Contains addr := fun h => b.stackInput addr ⟨h,
      slice_inside _ off 96 b.inputValid fits (by decide) _ hit⟩
    apply (child.preserves addr (fun h => away (inner_inside s b _ h)) (fun h => away (local_inside s b _ (local_region s ▸ h)))).trans
    exact frame_outside s b addr (fun h => away (frame_inside s b _ h))
  have zero := same 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zero
  rw [zero, same 96 (by decide)]
  simp only [rotate, readFp6, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion,
    Crypto.BlsFp6Neg.coefficientOffset]
  rw [show BitVec.ofNat 64 (96 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero]
  rfl

end Crypto.BlsFp6MulV.ARM64
