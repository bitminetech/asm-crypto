import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVFragments
import Proofs.KzgComputeChallenge.RISCVFinish

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Kzg.FrInverse.RISCV64 (epilogue run frame_exit restored_frame_matches)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots restoredFrame_pc restoredFrame_sp
  restoredFrame_memory restoredFrame_slot returned_other_register aligned_link)

theorem finish_code : finish = epilogue 0 := by
  rw [finish_bytes]
  rfl

structure FinishReady (s u : CPU) : Prop where
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  link : (s.reg 1#5).toNat % 2 = 0
  saved : ∀ i : Fin 13, u.mem.read64 (u.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) =
    s.reg (frameSlot i.val).register

theorem finish_effect {s u : CPU} (h : FinishReady s u) :
    let v := run finish u
    v.pc = s.reg 1#5 ∧ v.reg 2#5 = s.reg 2#5 ∧ v.mem = u.mem ∧
    v.reg 10#5 = u.reg 10#5 ∧
    (∀ i : Fin 13, v.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
    ∀ r ∈ ([3#5,4#5] : List Reg), v.reg r = u.reg r := by
  rw [finish_code,frame_exit,(restored_frame_matches u).1]
  dsimp only
  refine ⟨?_,?_,restoredFrame_memory _ _,?_,?_,?_⟩
  · rw [restoredFrame_pc]
    have target := h.saved ⟨0,by decide⟩
    change u.mem.read64 (u.reg 2#5 + 0#64) = s.reg 1#5 at target
    rw [show BitVec.ofNat 64 (Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset .key) = 0#64 from rfl,target]
    exact aligned_link _ h.link
  · rw [restoredFrame_sp]
    change u.reg 2#5 + 112#64 = _
    rw [h.stack,BitVec.sub_add_cancel]
  · exact returned_other_register .key u 10#5 (by decide) (by decide +kernel)
  · intro i
    have inside := (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    have notSP := (show ∀ j : Fin 13, (frameSlot j.val).register ≠ 2#5 by decide +kernel) i
    rw [restoredFrame_slot .key u _ inside notSP]
    change u.mem.read64 (u.reg 2#5 + BitVec.ofNat 64 (0 + 8 * (frameSlot i.val).index)) = _
    rw [Crypto.HMACSHA256.RISCV64.frameSlot_index,Nat.zero_add]
    exact h.saved i
  · intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> exact returned_other_register .key u _ (by decide) (by decide +kernel)

#print axioms finish_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
