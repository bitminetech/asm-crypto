import Proofs.BlsFp2NegLegacy.RISCVBody

namespace Crypto.BlsFp2NegLegacy.RISCV64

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
open Crypto.BlsFp2MulNr.RISCV64 (temporary output frameMemory)
open Crypto.BlsFp2Add.ARM64 (fieldRegion)
open Crypto.BlsFp12Conjugate (slice)

attribute [local irreducible] finished

def complete (s : CPU) := runDecoded ((callerLeave 48).map Op.core) (finished s)

structure ABI (s : CPU) : Prop where
  returns : (complete s).pc = s.reg 1#5
  stack : (complete s).reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, (complete s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : (complete s).mem = (finished s).mem

theorem saved_word (s : CPU) (b : Boundary s) (c : Body s) (i : Fin 13) :
    (finished s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg ((frameSlot i.val).register) := by
  have same : (finished s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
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
    have away : ¬(block (temporary s)).Contains addr := fun h =>
      have sh : (slice (stack s) 0 48).Contains addr := by simpa [slice, stack, block] using h
      apart addr ⟨sh, held⟩
    exact c.outside addr away
      (fun h => b.stackOutput addr ⟨inside, h⟩)
  exact same.trans (writeWords_word _ _ _ 13 i.val i.isLt (by decide))

set_option maxHeartbeats 3000000 in
theorem serial_abi (s : CPU) (b : Boundary s) (c : Body s) : ABI s := by
  have epilogue : complete s = Crypto.Poly1305.RISCV64.execute (callerLeave 48) (finished s) := run_core _ _
  have offset : temporary s + 48#64 = savedBase s := by
    simp [temporary, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  constructor
  · rw [epilogue, caller_return_pc, c.stack, offset]
    have link := saved_word s b c ⟨0, by decide⟩
    change (finished s).mem.read64 (savedBase s + 0#64) = s.reg 1#5 at link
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
    exact saved_word s b c i
  · rw [epilogue, caller_return_memory]

open Crypto.BlsFp2Add.ARM64 (readCoefficients)
open Crypto.BlsFp2MulNr.RISCV64 (input)

theorem serial_result (s : CPU) (b : Boundary s) :
    ABI s ∧ (readCoefficients (complete s).mem (output s)).values =
      BlsFp2Neg.reference (readCoefficients s.mem (input s)).bytes := by
  have c := body s b
  have ret := serial_abi s b c
  exact ⟨ret, by rw [ret.memory]; exact c.value⟩

#print axioms serial_result

end Crypto.BlsFp2NegLegacy.RISCV64
