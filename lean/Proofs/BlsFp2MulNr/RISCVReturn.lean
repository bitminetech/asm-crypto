import Proofs.BlsFp2MulNr.RISCVResult

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint copied_outside copyWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)

set_option maxRecDepth 18000
attribute [local irreducible] afterCopy afterAdd

def complete (s : CPU) := runDecoded ((callerLeave 48).map Op.core) (afterCopy s)

structure ABI (s : CPU) : Prop where
  returns : (complete s).pc = s.reg 1#5
  stack : (complete s).reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, (complete s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : (complete s).mem = (afterCopy s).mem

set_option maxHeartbeats 3000000 in
theorem copy_outside (s : CPU) (b : Boundary s) (p : Added s) (c : CopiedResult s) (addr : Word)
    (awayTemp : ¬(field (temporary s)).Contains addr)
    (awayResult : ¬(destination s).Contains addr) :
    (afterCopy s).mem.cells addr = (frameMemory s).cells addr := by
  have highValid : (field (output s + 48#64)).Valid :=
    slice_valid _ 48 48 b.resultValid (by change 48+48 ≤ 96; decide) (by decide)
  have highAway : ¬(field (output s + 48#64)).Contains addr := fun hit =>
    awayResult (slice_inside _ 48 48 b.resultValid (by change 48+48 ≤ 96; decide) (by decide) _ hit)
  have lowValid : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.resultValid (by change 0+48 ≤ 96; decide) (by decide)
  have lowAway : ¬(field (output s)).Contains addr := fun hit =>
    awayResult (slice_inside _ 0 48 b.resultValid (by change 0+48 ≤ 96; decide) (by decide) _ ((low_slice _).symm ▸ hit))
  have scratchValid : (field (temporary s)).Valid := scratch_eq s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide)
  rw [c.memory]
  have copied := copied_outside (afterAdd s).mem (output s) (temporary s) 6 lowValid addr lowAway
  apply copied.trans
  rw [p.memory]
  exact (writeWords_outside _ _ _ 6 addr (caller_outside_delta _ highValid addr highAway)).trans
    (writeWords_outside _ _ _ 6 addr (caller_outside_delta _ scratchValid addr awayTemp))

theorem saved_word (s : CPU) (b : Boundary s) (p : Added s) (c : CopiedResult s) (i : Fin 13) :
    (afterCopy s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg ((frameSlot i.val).register) := by
  have same : (afterCopy s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (frameMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    let addr := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have validFrame : (frame s).Valid :=
      slice_valid _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide)
    have held : (frame s).Contains addr := by
      change (frame s).Contains (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [← frame_addr, BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit : 8 * i.val + j.val < 112 := by have := i.isLt; have := j.isLt; omega
      exact caller_region_contains_offset _ validFrame _ fit
    have inside := slice_inside _ 48 112 b.stackValid (by change 48+112 ≤ 160; decide) (by decide) _ held
    have apart := slices_disjoint (stack s) 0 48 48 112 b.stackValid (by decide)
      (by change 48+112 ≤ 160; decide) (by decide) (by decide)
    have away : ¬(field (temporary s)).Contains addr := fun h =>
      have sh : (scratch s).Contains addr := (scratch_eq s).symm ▸ h
      apart addr ⟨sh, held⟩
    exact copy_outside s b p c addr away
      (fun h => b.stackResult addr ⟨inside, h⟩)
  exact same.trans (writeWords_word _ _ _ 13 i.val i.isLt (by decide))

set_option maxHeartbeats 3000000 in
theorem serial_abi (s : CPU) (b : Boundary s) (p : Added s) (c : CopiedResult s) : ABI s := by
  have epilogue : complete s = Crypto.Poly1305.RISCV64.execute (callerLeave 48) (afterCopy s) := run_core _ _
  have offset : temporary s + 48#64 = savedBase s := by
    simp [temporary, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  constructor
  · rw [epilogue, caller_return_pc, c.stack, offset]
    have link := saved_word s b p c ⟨0, by decide⟩
    change (afterCopy s).mem.read64 (savedBase s + 0#64) = s.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ b.evenReturn
  · rw [epilogue, caller_return_stack, c.stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [epilogue, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, c.stack, frameSlot_index i]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, offset]
    exact saved_word s b p c i
  · rw [epilogue, caller_return_memory]

end Crypto.BlsFp2MulNr.RISCV64
