import Proofs.SHA512Block.RISCV64SeedFinalizeFrame
import Proofs.SHA512Block.RISCV64GroupEffect

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure CallABIResult (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem restoreCall_abi (s body : CPU)
    (stack : body.reg 2#5 = savedBase s)
    (copied : ∀ i : Fin 13, body.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    CallABIResult s (execute (callerLeave 0) (execute seedFinalizeStatus body)) := by
  let before := execute seedFinalizeStatus body
  have status := seedFinalizeStatus_effect body
  have sp : before.reg 2#5 = savedBase s := status.2.1.trans stack
  have slots (i : Fin 13) : before.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
    (congrArg (fun m => m.read64 (savedBase s + wordOffset i.val)) status.2.2.1).trans (copied i)
  change CallABIResult s (execute (callerLeave 0) before)
  refine ⟨?_, ?_, (callerLeave_keeps_status before 0).trans status.1, ?_⟩
  · rw [caller_return_stack, sp, savedBase]
    exact BitVec.sub_add_cancel _ _
  · rw [caller_return_pc, sp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using slots 0
    rw [link]
    exact align_link _ returnEven
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot 0 before _ present, frameSlotAddress, sp, savedOffset, frameSlot_index i, Nat.zero_add]
    exact slots i

theorem savedWords (s : CPU) (old new : Arm64.Memory)
    (before : ∀ i : Fin 13, old.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (cells : ∀ i : Fin 13, ∀ j : Fin 8, new.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) =
      old.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val))
    (i : Fin 13) : new.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
  (read64_eq_of_cells _ (cells i)).trans (before i)

end Crypto.SHA512OneShot.RISCV64
