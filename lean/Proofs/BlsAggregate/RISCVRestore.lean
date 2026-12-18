import Proofs.BlsAggregate.RISCVCapture

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 720000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.SHA512Block.RISCV64 (wideLeave wideLeave_effect)
open Crypto.AES128CTR.RISCV64 (Op)

theorem restore_bytes : restore = (wideLeave 864).map Op.core := by decide +kernel

open Crypto.HMACSHA256.RISCV64 (FrameSlot)
open Crypto.Poly1305.RISCV64 (reloadSlot reloadedFrame callerLeave caller_leave_execution)
open Crypto.RISCV64 (Reg reg_put reg_advance)
open Crypto.SHA512Block.RISCV64 (FrameDataEqual frameOp)

private theorem reload_keeps (locals : Nat) (slots : List FrameSlot) (s : CPU) (r : Reg)
    (untouched : ∀ slot ∈ slots, slot.register ≠ r) :
    (slots.foldl (reloadSlot locals) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih _ (fun q h => untouched q (List.mem_cons_of_mem _ h)),
      reloadSlot, reg_put, if_neg (Ne.symm (untouched _ List.mem_cons_self)), reg_advance]
    split
    · rename_i clear
      rw [clear, Crypto.RISCV64.reg_zero]
    · rfl

private theorem narrow_status (t : CPU) (n : Nat) :
    (Crypto.Poly1305.RISCV64.execute (callerLeave n) t).reg 10#5 = t.reg 10#5 := by
  have stable : (reloadedFrame n t).reg 10#5 = t.reg 10#5 :=
    reload_keeps n frameSlots t 10#5 (by decide +kernel)
  rewrite [caller_leave_execution]
  generalize reloadedFrame n t = f at stable ⊢
  change ((f.advance 2).put 2#5 (f.reg 2#5 + BitVec.ofNat 64 (n + 112))).reg 10#5 = _
  rw [reg_put, if_neg (by decide), if_neg (by decide), reg_advance]
  exact stable

theorem restore_status (t : CPU) : (execute restore t).reg 10#5 = t.reg 10#5 := by
  rewrite [restore_bytes,lift_execute]
  have data := FrameDataEqual.run (s := t) (t := t) ⟨rfl,rfl⟩ (callerLeave 864) (by decide +kernel)
  have get {a b : CPU} (eq : FrameDataEqual a b) : a.reg 10#5 = b.reg 10#5 := by
    simp only [CPU.reg,eq.1]
  exact (get data).trans (narrow_status t 864)

structure Restored (origin before after : CPU) : Prop where
  stack : after.reg 2#5 = origin.reg 2#5
  returns : after.pc = origin.reg 1#5
  saved : ∀ i : Fin 13, after.reg (frameSlot i.val).register = origin.reg (frameSlot i.val).register
  memory : after.mem = before.mem
  status : after.reg 10#5 = before.reg 10#5

theorem restore_effect (s t : CPU) (sp : t.reg 2#5 = s.reg 2#5 - 976#64)
    (returnAligned : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5)
    (known : ∀ i : Fin 13,
      t.mem.read64 ((s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register) :
    Restored s t (execute restore t) := by
  have effects := wideLeave_effect t 864
  have run : execute restore t = Crypto.Poly1305.RISCV64.execute (wideLeave 864) t := by
    rw [restore_bytes,lift_execute]
  refine ⟨?_,?_,?_,?_,restore_status t⟩
  · rw [run,effects.1,sp]
    exact BitVec.sub_add_cancel _ _
  · have link : t.mem.read64 ((s.reg 2#5 - 112#64) + 0#64) = s.reg 1#5 := known 0
    rw [BitVec.add_zero] at link
    have addr : t.reg 2#5 + BitVec.ofNat 64 864 = s.reg 2#5 - 112#64 := by rw [sp];bv_omega
    rw [run,effects.2.1,addr,link,returnAligned]
  · intro i
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    rw [run,effects.2.2.2 _ (inside i),frameSlotAddress,savedOffset,
      Crypto.HMACSHA256.RISCV64.frameSlot_index i]
    have address : t.reg 2#5 + BitVec.ofNat 64 (864 + 8 * i.val) =
        (s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * i.val) := by
      rw [sp,BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact known i
  · rw [run]
    exact effects.2.2.1

#print axioms restore_bytes
#print axioms restore_status
#print axioms restore_effect

end Crypto.BlsAggregate.RISCV64
