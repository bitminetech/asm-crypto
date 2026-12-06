import Proofs.SHA512Block.RISCV64SeedWrapperResult
import Proofs.SHA512Block.RISCV64SeedWrapperData

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)

structure WrapperBodyOutside (s : CPU) (p : Addr) : Prop where
  init : 72 ≤ (p - (seedWrapperInitEntry s).reg 10#5).toNat
  updateFrame : 104 ≤ (p - savedBase (seedWrapperUpdateEntry s)).toNat
  updateCount : 8 ≤ (p - contextCount (seedUpdateEntered (seedWrapperUpdateEntry s))).toNat
  updateBuffer : 32 ≤ (p - contextBuffer (seedUpdateEntered (seedWrapperUpdateEntry s))).toNat
  finalFrame : 104 ≤ (p - savedBase (seedWrapperFinalEntry s)).toNat
  finalComp : outsideFrame (seedFinalizeEntered (seedWrapperFinalEntry s)) p
  finalBuffer : 128 ≤ (p - seedBuffer (seedFinalizeEntered (seedWrapperFinalEntry s))).toNat
  finalHash : 64 ≤ (p - (seedFinalizeEntered (seedWrapperFinalEntry s)).reg 10#5).toNat
  finalOutput : 64 ≤ (p - (seedFinalizeEntered (seedWrapperFinalEntry s)).reg 11#5).toNat

structure WrapperOutside (s : CPU) (p : Addr) : Prop extends WrapperBodyOutside s p where
  save : 104 ≤ (p - savedBase s).toNat

attribute [local irreducible] seedFinalizeEntered seedFinalizeReturned seedUpdateEntered seedUpdateReturned
  seedWrapperFinalEntry seedWrapperUpdateEntry seedWrapperInitEntry seedWrapperEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem body_outside (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed)
    (p : Addr) (outside : WrapperBodyOutside s p) :
    (seedWrapperReturning s).mem.cells p = (seedWrapperEntered s).mem.cells p := by
  have finalized : (seedWrapperFinalReturn s).mem.cells p = (seedWrapperFinalEntry s).mem.cells p := by
    rw [seedWrapperFinalReturn]
    exact seedFinalizeCall_outside (seedWrapperFinalEntry s) seed inv.final p outside.finalComp outside.finalFrame
      outside.finalBuffer outside.finalHash outside.finalOutput
  have finalPass : (seedWrapperFinalEntry s).mem = (seedWrapperUpdateReturn s).mem :=
    by rw [seedWrapperFinalEntry]; exact (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1.mem
  have updated : (seedWrapperUpdateReturn s).mem.cells p =
      (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.cells p := by
    rw [seedWrapperUpdateReturn]
    exact (seedUpdateCall_result _ inv.update inv.updateSaved).outside p outside.updateCount outside.updateBuffer
  have updateSave : (seedUpdateEntered (seedWrapperUpdateEntry s)).mem.cells p =
      (seedWrapperUpdateEntry s).mem.cells p := by
    rw [seedUpdateEntered, (caller_enter_execution _ 0).2.2]
    exact writeWords_outside _ _ _ 13 p outside.updateFrame
  have updatePass : (seedWrapperUpdateEntry s).mem = (seedWrapperInitReturn s).mem :=
    by rw [seedWrapperUpdateEntry]; exact (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.mem
  have initialized : (seedWrapperInitReturn s).mem.cells p = (seedWrapperInitEntry s).mem.cells p :=
    (seedInitCall_result _ inv.init).outside p outside.init
  have initPass : (seedWrapperInitEntry s).mem = (seedWrapperEntered s).mem :=
    by rw [seedWrapperInitEntry]; exact (seedWrapperInit_effect (seedWrapperEntered s)).1.mem
  have status : (seedWrapperReturning s).mem = (seedWrapperFinalReturn s).mem :=
    (seedFinalizeStatus_effect (seedWrapperFinalReturn s)).2.2.1
  rw [status, finalized, finalPass, updated, updateSave, updatePass, initialized, initPass]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_outside (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed)
    (p : Addr) (outside : WrapperOutside s p) :
    (seedWrapperReturned s).mem.cells p = s.mem.cells p := by
  have body := body_outside s seed inv p outside.toWrapperBodyOutside
  rw [seedWrapperReturned, caller_return_memory, body, seedWrapperEntered, (caller_enter_execution _ 208).2.2]
  exact writeWords_outside _ _ _ 13 p outside.save

structure WrapperSaved (s : CPU) : Prop where
  returnEven : (s.reg 1#5).toNat % 2 = 0
  slots : ∀ (i : Fin 13) (j : Fin 8),
    WrapperBodyOutside s (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val)

private theorem wrapperSavedWord (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed)
    (saved : WrapperSaved s) (i : Fin 13) :
    (seedWrapperReturning s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by
  have word : (seedWrapperEntered s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by
    rw [seedWrapperEntered]
    exact caller_enter_saved s 208 i
  rw [← word]
  apply read64_eq_of_cells
  intro j
  exact body_outside s seed inv _ (saved.slots i j)

private theorem wrapperSaveBase (s : CPU) :
    reservedStack s 208 + BitVec.ofNat 64 208 = savedBase s := by
  change s.reg 2#5 - 320#64 + 208#64 = s.reg 2#5 - 112#64
  rw [show 320#64 = 112#64 + 208#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem seedWrapper_abi (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed)
    (saved : WrapperSaved s) :
    (seedWrapperReturned s).pc = s.reg 1#5 ∧
      ∀ i : Fin 13, (seedWrapperReturned s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  let before := seedWrapperReturning s
  have sp : before.reg 2#5 = reservedStack s 208 :=
    (seedFinalizeStatus_effect (seedWrapperFinalReturn s)).2.1.trans (wrapperInner_stack s seed inv)
  have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  refine ⟨?_, ?_⟩
  · have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by
      simpa [wordOffset] using wrapperSavedWord s seed inv saved ⟨0, by decide⟩
    rw [seedWrapperReturned, caller_return_pc, sp, wrapperSaveBase, link]
    exact align_link _ saved.returnEven
  · intro i
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [seedWrapperReturned, caller_return_slot 208 before _ present, frameSlotAddress, sp, savedOffset,
      frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc, wrapperSaveBase]
    exact wrapperSavedWord s seed inv saved i

end Crypto.SHA512Block.RISCV64
