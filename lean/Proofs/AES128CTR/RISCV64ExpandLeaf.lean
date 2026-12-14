import Proofs.AES128CTR.RISCV64RegisterFrame
import Proofs.AES128CTR.RISCV64ExpandBody

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_slot caller_return_stack caller_return_pc caller_return_memory
  frameSlotAddress savedOffset savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlot_mem aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (region_store_delta address_delta)

def executeExpand (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerLeave 240) (executeExpandBody s)

structure ExpandLeafAccess (s : CPU) : Prop where
  body : ExpandBodyAccess s
  savedOutsideOutput : ∀ (i : Fin 13) (j : Fin 8),
    704 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.reg 11#5).toNat

private theorem expand_saved_base (s : CPU) : savedBase s = expandStack s + 240#64 := by
  unfold savedBase expandStack reservedStack
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem saved_base_floor (s : CPU) : savedBase s = (expandStack s - 320#64) + BitVec.ofNat 64 560 := by
  rw [expand_saved_base]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem saved_outside_work (s : CPU) (i : Fin 13) (j : Fin 8) :
    560 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (expandStack s - 320#64)).toNat := by
  have a := i.isLt
  have b := j.isLt
  rw [saved_base_floor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
private theorem final_schedule_round (s : CPU) :
    executeExpandBody s = executeScheduleRound (runScheduleRounds (expandScheduleStart s) 10) := rfl

attribute [local irreducible] executeExpandBody Crypto.Poly1305.RISCV64.execute

set_option maxRecDepth 8192 in
theorem expand_leaf_effect (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0) (access : ExpandLeafAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    let out := executeExpand s
    (∀ i : Fin 11, readPlanesAt out (expandOutputSlot s i) = schedulePlanes key i) ∧
    out.pc = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) ∧
    (∀ p, 704 ≤ (p - s.reg 11#5).toNat → 672 ≤ (p - (expandStack s - 320#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  have body := expand_body_effect base s key pc aligned access.body encoded
  dsimp only [executeExpand]
  generalize executeExpandBody s = ready at body ⊢
  let out := Crypto.Poly1305.RISCV64.execute (callerLeave 240) ready
  have memory : out.mem = ready.mem := caller_return_memory 240 ready
  have popBase : ready.reg 2#5 + BitVec.ofNat 64 240 = savedBase s := by rw [body.stack, expand_saved_base]
  have restored (i : Fin 13) : ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
    have read : ready.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        (expandSavedMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      exact body.outside _ ⟨access.savedOutsideOutput i j, saved_outside_work s i j⟩
    exact read.trans (writeWords_word _ _ _ _ i.val i.isLt (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold readPlanesAt
    rw [memory]
    exact body.values i
  · change out.pc = _
    rw [show out.pc = _ from caller_return_pc 240 ready, popBase]
    have link := restored 0
    change ready.mem.read64 (savedBase s + 0#64) = s.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact aligned_link _ ret
  · change out.reg 2#5 = _
    rw [show out.reg 2#5 = _ from caller_return_stack 240 ready, body.stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    change out.reg (frameSlot i.val).register = _
    rw [show out.reg (frameSlot i.val).register = _ from caller_return_slot 240 ready _ (frameSlot_mem i),
      frameSlotAddress, savedOffset, frameSlot_index, BitVec.ofNat_add, ← BitVec.add_assoc, popBase]
    exact restored i
  · intro p data stack
    have noSaves : 104 ≤ (p - savedBase s).toNat := by
      rw [saved_base_floor]
      exact region_store_delta _ _ _ _ _ (by decide) stack
    rw [memory]
    exact (body.outside p ⟨data, Nat.le_trans (by decide) stack⟩).trans (writeWords_outside _ _ _ _ _ noSaves)

private theorem expand_leave_preserves_return_word (s : CPU) :
    (Crypto.Poly1305.RISCV64.execute (callerLeave 240) s).reg 10#5 = s.reg 10#5 := by
  rw [← run_core]
  exact run_keeps_register _ _ _ (by decide +kernel)

attribute [local irreducible] runScheduleRounds executeBitslice

theorem expand_status_zero (s : CPU) : (executeExpand s).reg 10#5 = 0#64 := by
  have zero (u : CPU) : (executeBitslice u).reg 10#5 = 0#64 := by
    unfold executeBitslice
    rw [run_keeps_register leafLeaveCode _ 10#5 (by decide +kernel)]
    exact (bitslice_core_effect (runDecoded leafEnterCode u)).2.2.2.2
  unfold executeExpand
  rw [expand_leave_preserves_return_word]
  rw [final_schedule_round]
  unfold executeScheduleRound
  rw [run_keeps_register scheduleLatch _ 10#5 (by decide +kernel)]
  exact zero _

theorem expand_leaf_ref (base : BitVec 64) (s : CPU) (key : AES128Key) (pc : s.pc = expandPC base 0)
    (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0) (access : ExpandLeafAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec) (r : Fin 11) (b : Fin 4) :
    blockInPlanes (readPlanesAt (executeExpand s) (expandOutputSlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega) := by
  rw [(expand_leaf_effect base s key pc aligned ret access encoded).1 r]
  exact schedulePlanes_block key r b

end Crypto.AES128CTR.RISCV64
