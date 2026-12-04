import Proofs.BlsFp2MulNr.X86Result

namespace Crypto.BlsFp2MulNr.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copied_outside slice_valid slice_inside slices_disjoint)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_live
  savedBase savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.Poly1305.X86_64 (caller_leave_execution)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] afterAdd afterCopy

def complete (s : Cpu) := execute (returnCode 56#64 4) (afterCopy s)

theorem copy_keeps (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) (addr : Val)
    (out : ¬(whole (output s)).Contains addr)
    (tmp : ¬(field (temporary s)).Contains addr) (link : ¬(nestedLink s).Contains addr) :
    (byteView (afterCopy s).mem).cells addr = (baseMemory s).cells addr := by
  have low : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.outputValid (by change 0+48 ≤ 96; decide) (by decide)
  have hi : (field (output s + 48#64)).Valid :=
    slice_valid (whole (output s)) 48 48 b.outputValid (by change 48+48 ≤ 96; decide) (by decide)
  have awayLow : ¬(field (output s)).Contains addr := by
    intro h
    have held : (Crypto.BlsFp12Conjugate.slice (whole (output s)) 0 48).Contains addr := (low_slice _).symm ▸ h
    exact out (slice_inside _ 0 48 b.outputValid (by change 0+48 ≤ 96; decide) (by decide) _ held)
  have awayHigh : ¬(field (output s + 48#64)).Contains addr := fun h =>
    out (slice_inside _ 48 48 b.outputValid (by change 48+48 ≤ 96; decide) (by decide) _ h)
  have h : 48 ≤ (addr - (output s + 48#64)).toNat := caller_outside_delta _ hi addr awayHigh
  have t : 48 ≤ (addr - temporary s).toNat := caller_outside_delta _ (scratch_valid s b) addr tmp
  have l : 8 ≤ (addr - (nestedLink s).base).toNat := caller_outside_delta _ (nested_valid s b) addr link
  rw [c.memory]
  apply (copied_outside _ _ _ 6 low addr awayLow).trans
  rw [p.memory]
  unfold afterSum beforeSum afterDifference spill writeWords
  rw [writeWords_outside _ _ _ 6 addr h, writeWords_outside _ _ _ 6 addr h,
    write64_cells_outside _ _ _ _ l, writeWords_outside _ _ _ 6 addr t, write64_cells_outside _ _ _ _ l]

theorem outside (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) (addr : Val)
    (noStack : ¬(stack s).Contains addr) (noOutput : ¬(whole (output s)).Contains addr) :
    (byteView (afterCopy s).mem).cells addr = (byteView s.mem).cells addr :=
  (copy_keeps s b p c addr noOutput (fun h => noStack (scratch_inside s b addr h))
    (fun h => noStack (nested_inside s b addr h))).trans (base_preserves s b addr noStack)

private theorem saved_word (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) (i : Fin 6) :
    (afterCopy s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have same : (afterCopy s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro j
    let addr := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have valid : (saved s).Valid := slice_valid _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide)
    have held : (saved s).Contains addr := by
      change (saved s).Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)
      rw [← saved_addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have small : savedOffset i ≤ 40 := by fin_cases i <;> decide
      exact caller_region_contains_offset _ valid _ (by have hj := j.isLt; change savedOffset i+j.val < 48; omega)
    have within := slice_inside _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide) addr held
    have apart := slices_disjoint (stack s) 8 48 64 48 b.stackValid (by decide)
      (by change 64+48 ≤ 112; decide) (by decide) (by decide)
    have gap := slices_disjoint (stack s) 0 8 64 48 b.stackValid (by decide)
      (by change 64+48 ≤ 112; decide) (by decide) (by decide)
    exact copy_keeps s b p c addr (fun h => b.stackOutput addr ⟨within,h⟩)
      (fun h => by
        have sh : (scratch s).Contains addr := (scratch_eq s).symm ▸ h
        exact apart addr ⟨sh,held⟩)
      (fun h => gap addr ⟨h,held⟩)
  rw [same, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

private theorem saved_return (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) :
    (afterCopy s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  let addr := (outerLink s).base + BitVec.ofNat 64 j.val
  have held := caller_region_contains_offset _ b.linkValid j.val j.isLt
  exact outside s b p c addr (fun h => b.stackLink addr ⟨h,held⟩)
    (fun h => b.outputLink addr ⟨h,held⟩)

structure ABI (s : Cpu) : Prop where
  pc : (complete s).rip = s.mem.readSize .q (outerLink s).base
  stack : (complete s).regs.get .rsp = s.regs.get .rsp + 8#64
  live : (complete s).ms = none
  memory : (complete s).mem = (afterCopy s).mem
  saved : ∀ i : Fin 6, (complete s).regs.get (savedReg i) = s.regs.get (savedReg i)

theorem serial_abi (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) : ABI s := by
  have link : (afterCopy s).regs.get .rsp + 56#64 + 48#64 = (outerLink s).base := by
    rw [c.stack]
    simp [temporary, outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have same := saved_return s b p c
  have can : canonical ((afterCopy s).mem.readSize .q ((afterCopy s).regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [link, same]
    exact b.returnCanonical
  have endRun : complete s = restoredState (afterCopy s) 56#64 4 := caller_leave_execution _ _ _ c.live can
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link (afterCopy s) 56#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [endRun, pc, link, same]
  · rw [endRun, sp, c.stack]
    simp [temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [endRun, restored_live]; exact c.live
  · rw [endRun, mem]
  · intro i
    rw [endRun, restored_register, c.stack]
    have address : temporary s + 56#64 + BitVec.ofNat 64 (8 * (5-i.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      simp only [temporary, savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-104#64) 56#64, show -104#64 + 56#64 = -48#64 by decide]
    rw [address]
    exact saved_word s b p c i

end Crypto.BlsFp2MulNr.X86_64
