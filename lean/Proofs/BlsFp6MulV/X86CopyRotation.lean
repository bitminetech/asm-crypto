import Proofs.BlsFp6MulV.X86Child

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree coefficients_disjoint)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)

def afterHigh (s : Cpu) := Phase.high.run (afterChild s)
def afterMiddle (s : Cpu) := Phase.middle.run (afterHigh s)
def afterCopy (s : Cpu) := Phase.low.run (afterMiddle s)

structure Rotation (s : Cpu) : Prop where
  high : Phase.high.Effect (afterChild s) (afterHigh s)
  middle : Phase.middle.Effect (afterHigh s) (afterMiddle s)
  low : Phase.low.Effect (afterMiddle s) (afterCopy s)
  memory : byteView (afterCopy s).mem = copyRotation (byteView (afterChild s).mem) (output s) (input s) (temporary s)
  stack : (afterCopy s).regs.get .rsp = temporary s
  cursor : (afterCopy s).rip = s.rip + 566#64
  live : (afterCopy s).ms = none

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] afterChild afterCopy afterHigh afterMiddle

theorem rotation_effect (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace) : Rotation s := by
  have hsrc : Phase.high.source (afterChild s) = input s + 96#64 := congrArg (· + 96#64) c.src
  have hdst : Phase.high.target (afterChild s) = output s + 192#64 := congrArg (· + 192#64) c.dst
  have high : Phase.high.Effect (afterChild s) (afterHigh s) := by
    rw [afterHigh]
    apply phase_effect _ _ c.live
    · rw [hdst]; exact slice_valid (fullRegion (output s)) 192 96 b.outputValid (by change 192+96 ≤ 288; decide) (by decide)
    · rw [hsrc]; exact slice_valid (fullRegion (input s)) 96 96 b.inputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [hdst, hsrc]; exact coefficients_disjoint b.outputValid b.inputValid b.shares 2 1 (by decide)
  have msrc : Phase.middle.source (afterHigh s) = input s := by
    change (afterHigh s).regs.get .rbp + 0#64 = input s
    rw [BitVec.add_zero, high.savedSrc, c.src]
  have mdst : Phase.middle.target (afterHigh s) = output s + 96#64 :=
    congrArg (· + 96#64) (high.savedDst.trans c.dst)
  have middle : Phase.middle.Effect (afterHigh s) (afterMiddle s) := by
    rw [afterMiddle]
    apply phase_effect _ _ high.live
    · rw [mdst]; exact slice_valid (fullRegion (output s)) 96 96 b.outputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [msrc]
      simpa [slice] using slice_valid (fullRegion (input s)) 0 96 b.inputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [mdst, msrc]
      simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using
        coefficients_disjoint b.outputValid b.inputValid b.shares 1 0 (by decide)
  have lsrc : Phase.low.source (afterMiddle s) = temporary s := by
    change (afterMiddle s).regs.get .rsp + 0#64 = temporary s
    rw [BitVec.add_zero, middle.stack, high.stack, c.stack]
  have ldst : Phase.low.target (afterMiddle s) = output s := by
    change (afterMiddle s).regs.get .rbx + 0#64 = output s
    rw [BitVec.add_zero, middle.savedDst, high.savedDst, c.dst]
  have low : Phase.low.Effect (afterMiddle s) (afterCopy s) := by
    rw [afterCopy]
    apply phase_effect _ _ middle.live
    · rw [ldst]
      simpa [slice] using slice_valid (fullRegion (output s)) 0 96 b.outputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [lsrc]
      change (fp2Region (temporary s)).Valid
      rw [← scratch_region]
      exact slice_valid _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide)
    · rw [ldst, lsrc]
      intro addr both
      have out : (slice (fullRegion (output s)) 0 96).Contains addr := by
        simpa [slice, copiedRegion, fullRegion] using both.1
      have stored : (scratch s).Contains addr := (scratch_region s).symm ▸ both.2
      exact b.stackOutput addr ⟨slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ stored,
        slice_inside _ 0 96 b.outputValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩
  refine ⟨high, middle, low, ?_, ((low.stack.trans middle.stack).trans high.stack).trans c.stack, ?_, low.live⟩
  · rw [low.memory, middle.memory, high.memory, ldst, lsrc, mdst, msrc, hdst, hsrc]
    rfl
  · rw [low.pc, middle.pc, high.pc, c.returns, resume, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem rotated_words (s : Cpu) (b : Boundary s) {a : Authority} {trace} (childRun : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) :
    readFp6 (byteView (afterCopy s).mem) (output s) = rotate (readFp6 (byteView s.mem) (input s)) := by
  rw [r.memory, rotation_reads _ _ _ _ b.outputValid b.inputValid (by
    rw [← scratch_region]; exact slice_valid _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide))
    (fun addr h => by
      have hit : (scratch s).Contains addr := (scratch_region s).symm ▸ h.2
      exact b.stackOutput addr
        ⟨slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ hit, h.1⟩)
    b.shares, childRun.result]
  have same (off : Nat) (fits : off + 96 ≤ 288) :
      readFp2 (byteView (afterChild s).mem) (input s + BitVec.ofNat 64 off) =
      readFp2 (byteView s.mem) (input s + BitVec.ofNat 64 off) := by
    apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) off 96 b.inputValid fits (by decide))
    intro addr hit
    have away : ¬(stack s).Contains addr := fun h => b.stackInput addr ⟨h,
      slice_inside _ off 96 b.inputValid fits (by decide) _ hit⟩
    exact (childRun.outside addr
      (fun h => away (slice_inside _ 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide) _ h))
      (fun h => away (slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ h))).trans
      (before_child_outside s b p addr away)
  have zero := same 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zero
  rw [zero, same 96 (by decide)]
  simp only [rotate, readFp6, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion,
    Crypto.BlsFp6Neg.coefficientOffset]
  rw [show BitVec.ofNat 64 (96 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero]
  rfl

end Crypto.BlsFp6MulV.X86_64
