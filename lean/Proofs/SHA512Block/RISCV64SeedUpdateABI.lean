import Proofs.SHA512Block.RISCV64SeedUpdateCallSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_of_cell)

structure SeedUpdateSaved (s : CPU) : Prop where
  returnEven : (s.reg 1#5).toNat % 2 = 0
  slots : ∀ (i : Fin 13) (j : Fin 8),
    let a := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    8 ≤ (a - contextCount (seedUpdateEntered s)).toNat ∧
      32 ≤ (a - contextBuffer (seedUpdateEntered s)).toNat

private theorem seedUpdateReturning_mem (s : CPU) :
    (seedUpdateReturning s).mem = (seedUpdateBody s).mem :=
  (seedFinalizeStatus_effect (seedUpdateBody s)).2.2.1

attribute [local irreducible] seedUpdateExit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem seedUpdateRestoresSlot (s : CPU)
    (data : SeedUpdateData (seedUpdateEntered s) (seedUpdateBody s))
    (saved : SeedUpdateSaved s) (i : Fin 13) :
    (seedUpdateReturning s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := by
  rw [seedUpdateReturning_mem, ← caller_enter_saved s 0 i]
  apply read64_eq_of_cells
  intro j
  exact data.frame _ (saved.slots i j).1 (saved.slots i j).2

private theorem seedUpdateRestoresStack (s : CPU) (data : SeedUpdateData (seedUpdateEntered s) (seedUpdateBody s)) :
    (seedUpdateReturning s).reg 2#5 = savedBase s :=
  (seedFinalizeStatus_effect (seedUpdateBody s)).2.1.trans
    (data.stack.trans (seedFinalizeEntered_stack s))

structure SeedUpdateCallResult (s out : CPU) : Prop where
  count : out.mem.read64 (contextCount (seedUpdateEntered s)) = 32#64
  bytes : ∀ i < 32, out.mem.read8 (contextBuffer (seedUpdateEntered s) + BitVec.ofNat 64 i) =
    (seedUpdateEntered s).mem.read8 (seedUpdateInput (seedUpdateEntered s) + BitVec.ofNat 64 i)
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, 8 ≤ (p - contextCount (seedUpdateEntered s)).toNat →
    32 ≤ (p - contextBuffer (seedUpdateEntered s)).toNat →
    out.mem.cells p = (seedUpdateEntered s).mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedUpdateCall_result (s : CPU) (inv : SeedUpdateInput (seedUpdateEntered s))
    (saved : SeedUpdateSaved s) : SeedUpdateCallResult s (seedUpdateReturned s) := by
  let before := seedUpdateReturning s
  have data : SeedUpdateData (seedUpdateEntered s) (seedUpdateBody s) := seedUpdateData_effect _ inv
  have noStores : (seedUpdateReturned s).mem = (seedUpdateBody s).mem :=
    (caller_return_memory 0 before).trans (seedUpdateReturning_mem s)
  have sp := seedUpdateRestoresStack s data
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [noStores]
    exact data.count
  · intro i hi
    rw [noStores]
    exact data.bytes i hi
  · rw [seedUpdateReturned, caller_return_stack, sp, savedBase]
    exact BitVec.sub_add_cancel _ _
  · rw [seedUpdateReturned, caller_return_pc, sp]
    have ra := seedUpdateRestoresSlot s data saved ⟨0, by decide⟩
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using ra
    rw [link]
    exact align_link _ saved.returnEven
  · exact (callerLeave_keeps_status before 0).trans (seedFinalizeStatus_effect _).1
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [seedUpdateReturned, caller_return_slot 0 before _ present, frameSlotAddress, sp,
      savedOffset, frameSlot_index i, Nat.zero_add]
    exact seedUpdateRestoresSlot s data saved i
  · intro p count buffer
    rw [noStores]
    exact data.frame p count buffer

end Crypto.SHA512Block.RISCV64
