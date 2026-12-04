import Proofs.BlsFp6Sub.X86Serial

namespace Crypto.BlsFp6Sub.X86_64

open X86
open Crypto.X86_64 (savedReg byteView)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_word
  restored_stack_and_link restored_register restored_live)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem saved_word (s : Cpu) (b : Boundary s) (mem : MemoryProgress s (thirdReturned s) 3) (i : Fin 6) :
    (thirdReturned s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
  have same : (thirdReturned s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    apply Mem.readN_congr
    intro j room
    change j < 8 at room
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    have held : (savedArea s).Contains p := by
      change (savedArea s).Contains ((savedArea s).base + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saved_valid s b)
      change savedOffset i + j < 48
      have span : savedOffset i ≤ 40 := by fin_cases i <;> decide
      omega
    exact mem.frame p (saved_outside_nested s b p held) (fun lane _ overlap =>
      b.separateOutput p ⟨saved_in_stack s b p held, coefficient_in_full b.dstValid lane overlap⟩)
  rw [same, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

private theorem return_word (s : Cpu) (b : Boundary s) (mem : MemoryProgress s (thirdReturned s) 3) :
    (thirdReturned s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  apply Mem.readN_congr
  intro j room
  change j < 8 at room
  let p := (outerLink s).base + BitVec.ofNat 64 j
  have held : (outerLink s).Contains p :=
    caller_region_contains_offset _ b.outerLinkValid _ room
  exact clean_before_read s (thirdReturned s) b 3 mem p
    (fun overlap => b.separateReturn p ⟨overlap, held⟩)
    (fun lane _ overlap => b.outputReturn p ⟨coefficient_in_full b.dstValid lane overlap, held⟩)

def leftInput (s : Cpu) : Coefficients := readFp6 (byteView s.mem) (left s).base
def rightInput (s : Cpu) : Coefficients := readFp6 (byteView s.mem) (right s).base

structure Outcome (s out : Cpu) : Prop where
  words : readFp6 (byteView out.mem) (destination s).base = gatherFp6 (expectedCoefficient s)
  pc : out.rip = s.mem.readSize .q (outerLink s).base
  sp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none
  restored : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(destination s).Contains p → ¬(stack s).Contains p → out.mem.read p = s.mem.read p

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 10000 in
theorem serial (s : Cpu) (b : Boundary s) : Outcome s (fullRun s) := by
  let body := thirdReturned s
  obtain ⟨last, memory⟩ := body_effect s b
  have link : body.regs.get .rsp + 8#64 + 48#64 = (outerLink s).base := by
    rw [last.stack]
    simp [outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have sameLink := return_word s b memory
  have target : canonical (body.mem.readSize .q (body.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link, sameLink]
    exact b.returnCanonical
  unfold fullRun
  rw [caller_leave_execution _ _ _ last.live target]
  obtain ⟨sp, pc, sameMemory⟩ := restored_stack_and_link body 8#64 4
  refine ⟨?_, ?_, ?_, (restored_live _ _ _).trans last.live, ?_, ?_⟩
  · rw [sameMemory]
    unfold readFp6
    exact congrArg gatherFp6 (funext fun lane => memory.words lane lane.isLt)
  · rw [pc, link, sameLink]
  · rw [sp, last.stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro slot
    rw [restored_register, last.stack]
    have address : s.regs.get .rsp - 56#64 + 8#64 + BitVec.ofNat 64 (8 * (5 - slot.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset slot) := by
      simp only [savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-56#64) 8#64, show -56#64 + 8#64 = -48#64 by decide]
    rw [address]
    exact saved_word s b memory slot
  · intro p output stk
    rw [sameMemory]
    exact clean_before_read s body b 3 memory p stk
      (fun lane _ hit => output (coefficient_in_full b.dstValid lane hit))

attribute [local irreducible] fullRun

set_option maxHeartbeats 1800000 in
theorem serial_reference (s : Cpu) (b : Boundary s) :
    (readFp6 (byteView (fullRun s).mem) (destination s).base).values =
      reference (leftInput s).bytes (rightInput s).bytes := by
  have lhs : (leftInput s).canonical := ⟨b.leftCanonical 0, b.leftCanonical 1, b.leftCanonical 2⟩
  have rhs : (rightInput s).canonical := ⟨b.rightCanonical 0, b.rightCanonical 1, b.rightCanonical 2⟩
  have value := congrArg Coefficients.values (serial s b).words
  apply value.trans
  have same : gatherFp6 (expectedCoefficient s) = subtractCoefficients (leftInput s) (rightInput s) := rfl
  rw [same]
  exact coefficients_reference _ _ lhs rhs

end Crypto.BlsFp6Sub.X86_64
