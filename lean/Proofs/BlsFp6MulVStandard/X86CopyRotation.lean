import Proofs.BlsFp6MulVStandard.X86Child
import Proofs.BlsFp6MulVStandard.X86Rotation

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.BlsFp6MulV (copyRotation)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree coefficients_disjoint)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)

def afterHigh (t : Cpu) := Phase.high.run t
def afterMiddle (t : Cpu) := Phase.middle.run (afterHigh t)
def afterCopy (t : Cpu) := Phase.low.run (afterMiddle t)

structure Rotation (s t : Cpu) : Prop where
  high : Phase.high.Effect t (afterHigh t)
  middle : Phase.middle.Effect (afterHigh t) (afterMiddle t)
  low : Phase.low.Effect (afterMiddle t) (afterCopy t)
  memory : byteView (afterCopy t).mem = copyRotation (byteView t.mem) (output s) (input s) (temporary s)
  stack : (afterCopy t).regs.get .rsp = temporary s
  cursor : (afterCopy t).rip = s.rip + 566#64
  live : (afterCopy t).ms = none

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] afterCopy afterHigh afterMiddle

theorem rotation_effect (sha : Bool) (s t : Cpu)
    (inputValid : (fullRegion (input s)).Valid) (outputValid : (fullRegion (output s)).Valid)
    (stackValid : (stack s).Valid) (disjoint : (fullRegion (output s)).Disjoint (fullRegion (input s)))
    (stackOutput : (stack s).Disjoint (fullRegion (output s))) (c : ChildState sha s t) :
    Rotation s t := by
  have hsrc : Phase.high.source t = input s + 96#64 := congrArg (· + 96#64) c.src
  have hdst : Phase.high.target t = output s + 192#64 := congrArg (· + 192#64) c.dst
  have high : Phase.high.Effect t (afterHigh t) := by
    rw [afterHigh]
    apply phase_effect _ _ c.live
    · rw [hdst]; exact slice_valid (fullRegion (output s)) 192 96 outputValid (by change 192+96 ≤ 288; decide) (by decide)
    · rw [hsrc]; exact slice_valid (fullRegion (input s)) 96 96 inputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [hdst, hsrc]; exact coefficients_disjoint outputValid inputValid (.inr disjoint) 2 1 (by decide)
  have msrc : Phase.middle.source (afterHigh t) = input s := by
    change (afterHigh t).regs.get .rbp + 0#64 = input s
    rw [BitVec.add_zero, high.savedSrc, c.src]
  have mdst : Phase.middle.target (afterHigh t) = output s + 96#64 :=
    congrArg (· + 96#64) (high.savedDst.trans c.dst)
  have middle : Phase.middle.Effect (afterHigh t) (afterMiddle t) := by
    rw [afterMiddle]
    apply phase_effect _ _ high.live
    · rw [mdst]; exact slice_valid (fullRegion (output s)) 96 96 outputValid (by change 96+96 ≤ 288; decide) (by decide)
    · rw [msrc]
      simpa [slice] using slice_valid (fullRegion (input s)) 0 96 inputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [mdst, msrc]
      simpa [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] using
        coefficients_disjoint outputValid inputValid (.inr disjoint) 1 0 (by decide)
  have lsrc : Phase.low.source (afterMiddle t) = temporary s := by
    change (afterMiddle t).regs.get .rsp + 0#64 = temporary s
    rw [BitVec.add_zero, middle.stack, high.stack, c.stack]
  have ldst : Phase.low.target (afterMiddle t) = output s := by
    change (afterMiddle t).regs.get .rbx + 0#64 = output s
    rw [BitVec.add_zero, middle.savedDst, high.savedDst, c.dst]
  have low : Phase.low.Effect (afterMiddle t) (afterCopy t) := by
    rw [afterCopy]
    apply phase_effect _ _ middle.live
    · rw [ldst]
      simpa [slice] using slice_valid (fullRegion (output s)) 0 96 outputValid
        (by change 0+96 ≤ 288; decide) (by decide)
    · rw [lsrc]
      change (fp2Region (temporary s)).Valid
      rw [← scratch_region]
      exact slice_valid _ 40 96 stackValid (by change 40+96 ≤ 192; decide) (by decide)
    · rw [ldst, lsrc]
      intro addr both
      have out : (slice (fullRegion (output s)) 0 96).Contains addr := by
        simpa [slice, copiedRegion, fullRegion] using both.1
      have stored : (scratch s).Contains addr := (scratch_region s).symm ▸ both.2
      exact stackOutput addr ⟨slice_inside _ 40 96 stackValid (by change 40+96 ≤ 192; decide) (by decide) _ stored,
        slice_inside _ 0 96 outputValid (by change 0+96 ≤ 288; decide) (by decide) _ out⟩
  refine ⟨high, middle, low, ?_, ((low.stack.trans middle.stack).trans high.stack).trans c.stack, ?_, low.live⟩
  · rw [low.memory, middle.memory, high.memory, ldst, lsrc, mdst, msrc, hdst, hsrc]
    rfl
  · rw [low.pc, middle.pc, high.pc, c.returns, resume, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.BlsFp6MulVStandard.X86_64
