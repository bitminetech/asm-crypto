import Proofs.BlsFp2NegLegacy.X86Body

namespace Crypto.BlsFp2NegLegacy.X86_64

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
open Crypto.BlsFp2MulNr.X86_64 (temporary output)
open Crypto.BlsFp2Add.ARM64 (fieldRegion)

attribute [local irreducible] finished

def complete (adx : Bool) (s : Cpu) := execute (returnCode 56#64 4) (finished adx s)

theorem outside (adx : Bool) (s : Cpu) (b : Boundary adx s) (c : Body adx s) (addr : Val)
    (away : ¬(stack s).Contains addr) (out : ¬(fieldRegion (output s)).Contains addr) :
    (byteView (finished adx s).mem).cells addr = (byteView s.mem).cells addr := by
  rw [c.outside addr out
    (by rw [← scratch_eq]; exact fun hit => away (slice_inside _ 8 48 b.stackValid
      (by change 8+48 ≤ 112; decide) (by decide) addr hit))
    (fun hit => away (slice_inside _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide) addr hit)),
    ← (entry s b.live).mem]
  exact entry_outside s b.live b.stackValid addr away

private theorem saved_word (adx : Bool) (s : Cpu) (b : Boundary adx s) (c : Body adx s) (i : Fin 6) :
    (finished adx s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have same : (finished adx s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro j
    let addr := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have valid : (savedArea s).Valid := slice_valid _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide)
    have held : (savedArea s).Contains addr := by
      change (savedArea s).Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val)
      rw [← saved_addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have small : savedOffset i ≤ 40 := by fin_cases i <;> decide
      exact caller_region_contains_offset _ valid _ (by have hj := j.isLt; change savedOffset i+j.val < 48; omega)
    have within := slice_inside _ 64 48 b.stackValid (by change 64+48 ≤ 112; decide) (by decide) addr held
    have apart := slices_disjoint (stack s) 8 48 64 48 b.stackValid (by decide)
      (by change 64+48 ≤ 112; decide) (by decide) (by decide)
    have gap := slices_disjoint (stack s) 0 8 64 48 b.stackValid (by decide)
      (by change 64+48 ≤ 112; decide) (by decide) (by decide)
    exact c.outside addr (fun h => b.stackOutput addr ⟨within,h⟩)
      (fun h => by
        have sh : (Crypto.BlsFp12Conjugate.slice (stack s) 8 48).Contains addr := (scratch_eq s).symm ▸ h
        exact apart addr ⟨sh,held⟩)
      (fun h => gap addr ⟨h,held⟩)
  rw [same, ← frame_saved_memory .entry]
  exact frame_saved_word .entry s i

private theorem saved_return (adx : Bool) (s : Cpu) (b : Boundary adx s) (c : Body adx s) :
    (finished adx s).mem.readSize .q (outerLink s).base = s.mem.readSize .q (outerLink s).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  let addr := (outerLink s).base + BitVec.ofNat 64 j.val
  have held := caller_region_contains_offset _ b.linkValid j.val j.isLt
  exact outside adx s b c addr (fun h => b.stackLink addr ⟨h,held⟩)
    (fun h => b.outputLink addr ⟨h,held⟩)

structure ABI (adx : Bool) (s : Cpu) : Prop where
  pc : (complete adx s).rip = s.mem.readSize .q (outerLink s).base
  stack : (complete adx s).regs.get .rsp = s.regs.get .rsp + 8#64
  live : (complete adx s).ms = none
  memory : (complete adx s).mem = (finished adx s).mem
  saved : ∀ i : Fin 6, (complete adx s).regs.get (savedReg i) = s.regs.get (savedReg i)

theorem serial_abi (adx : Bool) (s : Cpu) (b : Boundary adx s) (c : Body adx s) : ABI adx s := by
  have link : (finished adx s).regs.get .rsp + 56#64 + 48#64 = (outerLink s).base := by
    rw [c.stack]
    simp [temporary, outerLink, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have same := saved_return adx s b c
  have can : canonical ((finished adx s).mem.readSize .q ((finished adx s).regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [link, same]
    exact b.returnCanonical
  have endRun : complete adx s = restoredState (finished adx s) 56#64 4 := caller_leave_execution _ _ _ c.live can
  obtain ⟨sp, pc, mem⟩ := restored_stack_and_link (finished adx s) 56#64 4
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
    exact saved_word adx s b c i

open Crypto.BlsFp2Add.ARM64 (readCoefficients)
open Crypto.BlsFp2MulNr.X86_64 (input)

theorem serial_result (adx : Bool) (s : Cpu) (b : Boundary adx s) :
    ABI adx s ∧ (readCoefficients (byteView (complete adx s).mem) (output s)).values =
      BlsFp2Neg.reference (readCoefficients (byteView s.mem) (input s)).bytes := by
  have c := body adx s b
  have ret := serial_abi adx s b c
  exact ⟨ret, by rw [ret.memory]; exact c.value⟩

#print axioms serial_result

end Crypto.BlsFp2NegLegacy.X86_64
