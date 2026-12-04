import Proofs.BlsFp6MulV.X86CopyRotation

namespace Crypto.BlsFp6MulV.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_live
  savedBase savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.Poly1305.X86_64 (caller_leave_execution)

set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
attribute [local irreducible] afterCopy afterChild

def complete (s : Cpu) := execute (returnCode 104#64 4) (afterCopy s)

theorem copy_keeps (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) (addr : Val)
    (noOut : ¬(fullRegion (output s)).Contains addr) (noInner : ¬(innerStack s).Contains addr)
    (noTmp : ¬(scratch s).Contains addr) (noLink : ¬(innerLink s).Contains addr) :
    (byteView (afterCopy s).mem).cells addr = (byteView (pushedMemory s 6)).cells addr := by
  have valid := slice_valid (stack s) 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide)
  have dist := caller_outside_delta _ valid addr noLink
  rw [r.memory]
  apply (rotation_outside _ _ _ _ addr b.outputValid noOut).trans
  apply (c.outside addr noInner noTmp).trans
  rw [child_memory s p]
  exact write64_cells_outside _ _ _ _ dist

theorem outside (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) (addr : Val)
    (noStack : ¬(stack s).Contains addr) (noOutput : ¬(fullRegion (output s)).Contains addr) :
    (byteView (afterCopy s).mem).cells addr = (byteView s.mem).cells addr := by
  apply (copy_keeps s b c p r addr noOutput
    (fun h => noStack (slice_inside _ 0 112 b.stackValid (by change 0+112 ≤ 272; decide) (by decide) _ h))
    (fun h => noStack (slice_inside _ 120 96 b.stackValid (by change 120+96 ≤ 272; decide) (by decide) _ h))
    (fun h => noStack (slice_inside _ 112 8 b.stackValid (by change 112+8 ≤ 272; decide) (by decide) _ h))).trans
  exact pushes_outside s b addr (fun h => noStack (slice_inside _ 224 48 b.stackValid
    (by change 224+48 ≤ 272; decide) (by decide) _ h))

private theorem saved_word (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) (i : Fin 6) :
    (afterCopy s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have same : (afterCopy s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro j
    let addr := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have valid : (frame s).Valid := slice_valid _ 224 48 b.stackValid (by change 224+48 ≤ 272; decide) (by decide)
    have held : (frame s).Contains addr := by
      change (frame s).Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)
      rw [← show (frame s).base = savedBase s from frame_base s, BitVec.add_assoc, ← BitVec.ofNat_add]
      have small : savedOffset i ≤ 40 := by fin_cases i <;> decide
      exact caller_region_contains_offset _ valid _ (by have hj := j.isLt; change savedOffset i+j.val < 48; omega)
    have within := slice_inside _ 224 48 b.stackValid (by change 224+48 ≤ 272; decide) (by decide) addr held
    have withinHigh := slices_disjoint (stack s) 120 96 224 48 b.stackValid (by decide)
      (by change 224+48 ≤ 272; decide) (by decide) (by decide)
    have withinLow := slices_disjoint (stack s) 0 112 224 48 b.stackValid (by decide)
      (by change 224+48 ≤ 272; decide) (by decide) (by decide)
    have withinLink := slices_disjoint (stack s) 112 8 224 48 b.stackValid (by decide)
      (by change 224+48 ≤ 272; decide) (by decide) (by decide)
    exact copy_keeps s b c p r addr (fun h => b.stackOutput addr ⟨within,h⟩)
      (fun h => withinLow addr ⟨h,held⟩) (fun h => withinHigh addr ⟨h,held⟩)
      (fun h => withinLink addr ⟨h,held⟩)
  rw [same, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

theorem saved_return (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) :
    (afterCopy s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  let addr := (outerLink s).base + BitVec.ofNat 64 j.val
  have held := caller_region_contains_offset _ b.linkValid j.val j.isLt
  exact outside s b c p r addr (fun h => b.stackLink addr ⟨h,held⟩) (fun h => b.outputLink addr ⟨h,held⟩)

structure ABI (s : Cpu) : Prop where
  pc : (complete s).rip = s.mem.readSize .q (outerLink s).base
  stack : (complete s).regs.get .rsp = s.regs.get .rsp + 8#64
  live : (complete s).ms = none
  memory : (complete s).mem = (afterCopy s).mem
  saved : ∀ i : Fin 6, (complete s).regs.get (savedReg i) = s.regs.get (savedReg i)

theorem serial_abi (s : Cpu) (b : Boundary s) {a : Authority} {trace} (c : ChildExecution s a trace)
    (p : Prepared s (arguments s)) (r : Rotation s) : ABI s := by
  have link : (afterCopy s).regs.get .rsp + 104#64 + 48#64 = (outerLink s).base := by
    rw [r.stack]
    simp [temporary, outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have same := saved_return s b c p r
  have can : canonical ((afterCopy s).mem.readSize .q ((afterCopy s).regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [link, same]
    exact b.returnCanonical
  have endRun : complete s = restoredState (afterCopy s) 104#64 4 := caller_leave_execution _ _ _ r.live can
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link (afterCopy s) 104#64 4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [endRun, pc, link, same]
  · rw [endRun, sp, r.stack]
    simp [temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [endRun, restored_live]; exact r.live
  · rw [endRun, mem]
  · intro i
    rw [endRun, restored_register, r.stack]
    have address : temporary s + 104#64 + BitVec.ofNat 64 (8 * (5-i.val)) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      simp only [temporary, savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-152#64) 104#64, show -152#64 + 104#64 = -48#64 by decide]
    rw [address]
    exact saved_word s b c p r i

end Crypto.BlsFp6MulV.X86_64
