import Proofs.BlsFp6MulVStandard.RISCVCopyRotation

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6MulV (rotation_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

set_option maxRecDepth 18000
attribute [local irreducible] afterChild

def complete (s : CPU) := runDecoded ((callerLeave 96).map Op.core) (afterCopy s)

structure ABI (s : CPU) : Prop where
  returns : (complete s).pc = s.reg 1#5
  stack : (complete s).reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, (complete s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : (complete s).mem = (afterCopy s).mem

theorem saved_word (s : CPU) (b : Boundary s) (c : ChildState s (afterChild s)) (r : Rotation s) (i : Fin 13) :
    (afterCopy s).mem.read64 (frameAddress s + BitVec.ofNat 64 (8 * i.val)) = s.reg ((frameSlot i.val).register) := by
  have same : (afterCopy s).mem.read64 (frameAddress s + BitVec.ofNat 64 (8 * i.val)) =
      (frameMemory s).read64 (frameAddress s + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells _
    intro j
    let addr := frameAddress s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have validFrame : (frame s).Valid :=
      slice_valid _ 128 112 b.stackValid (by change 128+112 ≤ 240; decide) (by decide)
    have held : (frame s).Contains addr := by
      change (frame s).Contains (frameAddress s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      have fit : 8 * i.val + j.val < 112 := by have := i.isLt; have := j.isLt; omega
      exact caller_region_contains_offset _ validFrame _ fit
    have inside := slice_inside _ 128 112 b.stackValid (by change 128+112 ≤ 240; decide) (by decide) _ held
    have apart := slices_disjoint (stack s) 0 32 128 112 b.stackValid (by decide)
      (by change 128+112 ≤ 240; decide) (by decide) (by decide)
    have apartLocal := slices_disjoint (stack s) 32 96 128 112 b.stackValid (by decide)
      (by change 128+112 ≤ 240; decide) (by decide) (by decide)
    have out : ¬(fullRegion (output s)).Contains addr := fun h => b.stackResult addr ⟨inside,h⟩
    rw [r.memory]
    exact (rotation_outside _ _ _ _ addr b.resultValid out).trans
      ((c.outside addr (fun h => apart addr ⟨h,held⟩) (fun h => apartLocal addr ⟨h,held⟩)).trans
        (congrArg (fun m : Arm64.Memory => m.cells addr) (child_mem s (entered_effect s))))
  exact same.trans (writeWords_word _ _ _ 13 i.val i.isLt (by decide))

set_option maxHeartbeats 3000000 in
theorem serial_abi (s : CPU) (b : Boundary s) (c : ChildState s (afterChild s)) (r : Rotation s) : ABI s := by
  have epilogue : complete s = Crypto.Poly1305.RISCV64.execute (callerLeave 96) (afterCopy s) := run_core _ _
  have offset : temporary s + 96#64 = frameAddress s := by
    simp [temporary, frameAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  constructor
  · rw [epilogue, caller_return_pc, r.stack, offset]
    have link := saved_word s b c r ⟨0, by decide⟩
    change (afterCopy s).mem.read64 (frameAddress s + 0#64) = s.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ b.evenReturn
  · rw [epilogue, caller_return_stack, r.stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [epilogue, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, r.stack, frameSlot_index i]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, offset]
    exact saved_word s b c r i
  · rw [epilogue, caller_return_memory]

end Crypto.BlsFp6MulVStandard.RISCV64
