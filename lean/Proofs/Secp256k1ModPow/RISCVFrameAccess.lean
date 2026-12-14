import Proofs.Secp256k1ModPow.RISCVCopyAccess

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots saveOne loadOne enterCode returnCode)

private theorem save_data (slots : List FrameSlot) (s : CPU)
    (granted : ∀ slot ∈ slots,
      (Access.write (s.reg 2 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants (slots.map fun slot => liftFrame (saveOne .hkdfExpand slot)) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot rest ih =>
    let store := liftFrame (saveOne .hkdfExpand slot)
    change ((store.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (rest.map fun slot => liftFrame (saveOne .hkdfExpand slot)) (store.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted s.mem && true = true
      exact Bool.and_eq_true_iff.mpr ⟨granted slot List.mem_cons_self, rfl⟩
    · intro next member
      rw [show (store.step s).reg 2 = s.reg 2 from rfl]
      exact allowed_after store s _ (granted next (List.mem_cons_of_mem _ member))

private theorem restore_data (slots : List FrameSlot) (s : CPU)
    (safe : ∀ slot ∈ slots, slot.register ≠ 2#5)
    (granted : ∀ slot ∈ slots,
      (Access.read (s.reg 2 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants ((slots.map fun slot => liftFrame (loadOne .hkdfExpand slot)) ++ [scalar (.addi 2 2 208) 2, scalar .ret 2]) s := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl, trivial⟩
  | cons slot rest ih =>
    let load := liftFrame (loadOne .hkdfExpand slot)
    change ((load.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants ((rest.map fun slot => liftFrame (loadOne .hkdfExpand slot)) ++ [scalar (.addi 2 2 208) 2, scalar .ret 2])
        (load.step s)
    refine ⟨?_, ih _ (fun q h => safe q (List.mem_cons_of_mem _ h)) ?_⟩
    · change (Access.read (s.reg 2 + BitVec.ofNat 64 (96 + 8 * slot.index)) .double).permitted s.mem && true = true
      exact Bool.and_eq_true_iff.mpr ⟨granted slot List.mem_cons_self, rfl⟩
    · intro next member
      have stack : (load.step s).reg 2 = s.reg 2 := by
        change ((s.advance 2).put slot.register _).reg 2 = _
        rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Reg) ≠ 0),
          if_neg (show (2 : Reg) ≠ slot.register from Ne.symm (safe slot List.mem_cons_self))]
        rfl
      rw [stack]
      exact allowed_after load s _ (granted next (List.mem_cons_of_mem _ member))

private theorem slot_bound : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel

set_option maxRecDepth 12000 in
theorem spill_data (s : CPU)
    (granted : ∀ i : Fin 13,
      (Access.write (s.reg 2 - 208#64 + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted s.mem = true) :
    DataGrants spill s := by
  let reserve := scalar (.addi 2 2 (-208#64)) 2
  let next := reserve.step s
  have space : next.reg 2 = s.reg 2 - 208#64 := by
    change ((s.advance 2).put 2 (s.reg 2 + (-208#64))).reg 2 = _
    rw [Crypto.RISCV64.reg_put, BitVec.sub_eq_add_neg]
    rfl
  rw [spill_matches, enterCode, List.map_cons]
  change DataGrants (reserve :: (frameSlots.map fun slot => liftFrame (saveOne .hkdfExpand slot))) s
  refine ⟨rfl, save_data frameSlots next ?_⟩
  intro slot member
  rw [space, show next.mem = s.mem from rfl]
  exact granted ⟨slot.index, slot_bound slot member⟩

theorem unspill_data (s : CPU)
    (granted : ∀ i : Fin 13, (Access.read (s.reg 2 + BitVec.ofNat 64 (96 + 8 * i.val)) .double).permitted s.mem = true) :
    DataGrants unspill s := by
  rw [unspill_matches, returnCode, List.map_append]
  exact restore_data frameSlots s (by decide +kernel) (fun slot member => granted ⟨slot.index, slot_bound slot member⟩)

end Crypto.Secp256k1.ModPow.RISCV64
