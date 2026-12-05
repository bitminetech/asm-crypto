import Proofs.BlsFpFromBytes64.RISCVInitial

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append align_link)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.X25519.Add.RISCV64 (scalar)

def slotReg (n : Nat) : Reg := saved[n]?.getD 0

private theorem save_plan : saved.zipIdx = (List.range 13).map (fun n => (slotReg n, n)) := by decide +kernel

private theorem write_slots (s : CPU) (n : Nat) :
    spill s ((List.range n).map (fun k => (slotReg k, k))) =
      writeWords s.mem (s.reg 2#5 + 144#64) (fun k => s.reg (slotReg k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spill at ih ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, ih, writeWords]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem captured_slot (s : CPU) (i : Fin 13) :
    (captured s).mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) = s.reg (slotReg i.val) := by
  change (spill (reserve s) saved.zipIdx).read64 _ = _
  rw [save_plan, write_slots]
  have sp : (reserve s).reg 2#5 = s.reg 2#5 - 256#64 := by
    change (s.put 2#5 (s.reg 2#5 - 256#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  have position : (reserve s).reg 2#5 + 144#64 = (savedArea s).base := by
    rw [sp, saved_area_base]
    change s.reg 2#5 - 256#64 + 144#64 = s.reg 2#5 - 112#64
    bv_omega
  rw [position, writeWords_word _ _ _ 13 i.val i.isLt (by decide)]
  have other : slotReg i.val ≠ 2#5 := by fin_cases i <;> decide +kernel
  have nonzero : slotReg i.val ≠ 0 := by fin_cases i <;> decide +kernel
  change (s.put 2#5 (s.reg 2#5 - 256#64)).reg (slotReg i.val) = _
  rw [Crypto.RISCV64.reg_put, if_neg other, if_neg nonzero]

def reload (slot : Reg × Nat) : Op :=
  scalar (.load .double slot.1 2 (BitVec.ofNat 64 (144 + 8 * slot.2))) 2

def restoreSlot (s : CPU) (slot : Reg × Nat) : CPU :=
  (s.advance 2).put slot.1 (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (144 + 8 * slot.2)))

def restore (s : CPU) : CPU := saved.zipIdx.foldl restoreSlot s

def returnState (s : CPU) : CPU :=
  let recovered := restore s
  {recovered.put 2#5 (s.reg 2#5 + 256#64) with pc := recovered.reg 1#5 &&& 18446744073709551614#64}

private theorem reload_effect (s : CPU) (slot : Reg × Nat) : (reload slot).step s = restoreSlot s slot := rfl

private theorem reloads_effect (s : CPU) (slots : List (Reg × Nat)) :
    execute (slots.map reload) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    change execute (rest.map reload) ((reload slot).step s) = _
    rw [reload_effect, List.foldl_cons, ih]

private theorem restore_sp (s : CPU) (slots : List (Reg × Nat))
    (other : ∀ slot ∈ slots, slot.1 ≠ 2#5) :
    (slots.foldl restoreSlot s).reg 2#5 = s.reg 2#5 := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih _ (fun item hit => other item (List.mem_cons_of_mem _ hit))]
    unfold restoreSlot
    rw [Crypto.RISCV64.reg_put, if_neg (Ne.symm (other _ List.mem_cons_self))]
    rfl

private theorem restore_mem (s : CPU) (slots : List (Reg × Nat)) :
    (slots.foldl restoreSlot s).mem = s.mem := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => rw [List.foldl_cons, ih]; rfl

private theorem restore_other (s : CPU) (slots : List (Reg × Nat)) (r : Reg)
    (apart : ∀ slot ∈ slots, slot.1 ≠ r) : (slots.foldl restoreSlot s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih _ (fun item hit => apart item (List.mem_cons_of_mem _ hit))]
    change ((s.advance 2).put slot.1 _).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg (Ne.symm (apart _ List.mem_cons_self))]
    split
    · rename_i h; rw [h, Crypto.RISCV64.reg_zero]
    · rfl

private theorem restore_member (s : CPU) (slots : List (Reg × Nat)) (target : Reg × Nat)
    (present : target ∈ slots) (noSP : ∀ item ∈ slots, item.1 ≠ 2#5)
    (different : ∀ a ∈ slots, ∀ b ∈ slots, a.1 = b.1 → a = b)
    (nodup : slots.Nodup) (alive : target.1 ≠ 0) :
    (slots.foldl restoreSlot s).reg target.1 = s.mem.read64
      (s.reg 2#5 + BitVec.ofNat 64 (144 + 8 * target.2)) := by
  induction slots generalizing s with
  | nil => exact False.elim (List.not_mem_nil present)
  | cons slot rest ih =>
    rw [List.foldl_cons]
    have sp (item) (hit : item ∈ rest) := noSP item (List.mem_cons_of_mem _ hit)
    have unique (a) (ha : a ∈ rest) (b) (hb : b ∈ rest) := different a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rcases List.mem_cons.mp present with rfl | next
    · rw [restore_other _ _ _ (fun item hit same =>
        (List.nodup_cons.mp nodup).1 (different item (List.mem_cons_of_mem _ hit) _ List.mem_cons_self same ▸ hit))]
      simp only [restoreSlot, Crypto.RISCV64.reg_put, if_neg alive, if_pos rfl, if_true]
    · rw [ih _ next sp unique (List.nodup_cons.mp nodup).2, restore_mem_elim s slot]
      exact congrArg (fun v => s.mem.read64 (v + BitVec.ofNat 64 (144 + 8 * target.2)))
        (by
          unfold restoreSlot
          rw [Crypto.RISCV64.reg_put, if_neg (Ne.symm (noSP _ List.mem_cons_self))]
          rfl)
where
  restore_mem_elim (s : CPU) (slot : Reg × Nat) : (restoreSlot s slot).mem = s.mem := rfl

private theorem leave_finish (s : CPU) :
    execute [scalar (.addi 2 2 256) 2, scalar .ret 2] s =
      {s.put 2#5 (s.reg 2#5 + 256#64) with pc := s.reg 1#5 &&& 18446744073709551614#64} := by
  change (scalar .ret 2).step ((scalar (.addi 2 2 256) 2).step s) = _
  have released : (scalar (.addi 2 2 256) 2).step s = (s.advance 2).put 2#5 (s.reg 2#5 + 256#64) := rfl
  rw [released]
  have linkAt : ((s.advance 2).put 2#5 (s.reg 2#5 + 256#64)).reg 1#5 = s.reg 1#5 := by
    rw [Crypto.RISCV64.reg_put]
    rfl
  change {((s.advance 2).put 2#5 (s.reg 2#5 + 256#64)) with
    pc := ((s.advance 2).put 2#5 (s.reg 2#5 + 256#64)).reg 1#5 &&& 18446744073709551614#64} = _
  rw [linkAt]
  rfl

attribute [local irreducible] restore

theorem leave_effect (s : CPU) : execute leave s = returnState s := by
  have partition : leave = saved.zipIdx.map reload ++ [scalar (.addi 2 2 256) 2, scalar .ret 2] := rfl
  have reloads : execute (saved.zipIdx.map reload) s = restore s := by
    unfold restore
    exact reloads_effect s _
  have stack : (restore s).reg 2#5 = s.reg 2#5 := by
    unfold restore
    exact restore_sp s _ (by decide +kernel)
  rw [partition, execute_append, reloads, leave_finish, stack, returnState]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem return_slot (s : CPU) (i : Fin 13) :
    (returnState s).reg (slotReg i.val) = s.mem.read64
      (s.reg 2#5 + BitVec.ofNat 64 (144 + 8 * i.val)) := by
  have present : (slotReg i.val, i.val) ∈ saved.zipIdx := by fin_cases i <;> decide +kernel
  have alive : slotReg i.val ≠ 0 := by fin_cases i <;> decide +kernel
  have other : slotReg i.val ≠ 2#5 := by fin_cases i <;> decide +kernel
  change ((restore s).put 2#5 (s.reg 2#5 + 256#64)).reg (slotReg i.val) = _
  rw [Crypto.RISCV64.reg_put, if_neg alive, if_neg other]
  unfold restore
  exact restore_member s _ _ present (by decide +kernel) (by decide +kernel) (by decide +kernel) alive

theorem return_mem (s : CPU) : (returnState s).mem = s.mem := by
  change (restore s).mem = _
  unfold restore
  exact restore_mem s _

theorem return_sp (s : CPU) : (returnState s).reg 2#5 = s.reg 2#5 + 256#64 := by
  change ((restore s).put 2#5 (s.reg 2#5 + 256#64)).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put]
  rfl

theorem return_pc (s : CPU) :
    (returnState s).pc = s.mem.read64 (s.reg 2#5 + 144#64) &&& 18446744073709551614#64 := by
  change (restore s).reg 1#5 &&& 18446744073709551614#64 = _
  have loaded := restore_member s saved.zipIdx (1#5, 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold restore
  rw [loaded]
  rfl

end Crypto.BlsFpFromBytes64.RISCV64
