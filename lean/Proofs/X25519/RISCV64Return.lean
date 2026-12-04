import Proofs.X25519.RISCV64EntryReplay
import Proofs.RISCV64.RegionPermissions

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access InRegion reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.RISCV64 (aligned_link allPerm_eq_of_perm)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_read)

def reloads : List Op := savedRegs.zipIdx.map restoreSlot
def release : List Op := [scalar (.addi 2 2 624) 4, scalar .ret 2]
def returned (s : CPU) : CPU := run epilogue s

theorem epilogue_parts : epilogue = reloads ++ release := rfl

private theorem restore_one (slot : Reg × Nat) (s : CPU) :
    (restoreSlot slot).step s = (s.advance 4).put slot.1
      (s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (512 + 8 * slot.2))) := rfl

private theorem reloads_keep (s : CPU) (r : Reg) (slots : List (Reg × Nat))
    (separate : ∀ slot ∈ slots, slot.1 ≠ r) :
    (run (slots.map restoreSlot) s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons head tail ih =>
    change (run (tail.map restoreSlot) ((restoreSlot head).step s)).reg r = _
    rw [ih _ (fun slot here => separate slot (List.mem_cons_of_mem _ here)), restore_one, reg_put,
      if_neg (separate head List.mem_cons_self).symm, reg_advance]
    split
    · next zero => subst r; rfl
    · rfl

private theorem reloads_register (s : CPU) (exit : Reg × Nat) (slots : List (Reg × Nat)) (hit : exit ∈ slots)
    (unique : (slots.map Prod.fst).Nodup) (valid : ∀ cell ∈ slots, cell.1 ≠ 2 ∧ cell.1 ≠ 0) :
    (run (slots.map restoreSlot) s).reg exit.1 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (512 + 8 * exit.2)) := by
  induction slots generalizing s with
  | nil => cases hit
  | cons r tail ih =>
    have rValid := valid r List.mem_cons_self
    have tailValid (cell : Reg × Nat) (seen : cell ∈ tail) := valid cell (List.mem_cons_of_mem _ seen)
    simp only [List.map_cons, List.nodup_cons] at unique
    change (run (tail.map restoreSlot) ((restoreSlot r).step s)).reg exit.1 = _
    rcases List.mem_cons.mp hit with same | later
    · subst r
      have keep (cell : Reg × Nat) (present : cell ∈ tail) : cell.1 ≠ exit.1 :=
        fun eq => unique.1 (List.mem_map.mpr ⟨cell, present, eq⟩)
      rw [reloads_keep _ _ _ keep, restore_one, reg_put, if_neg rValid.2, if_pos rfl]
    · rw [ih _ later unique.2 tailValid, restore_one, reg_put, if_neg (by decide : (2 : Reg) ≠ 0),
        if_neg rValid.1.symm, reg_advance]
      rfl

private theorem saves_read (s : CPU) (i : Fin 13) :
    (run reloads s).reg savedRegs[i.val]! = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (512 + 8 * i.val)) := by
  have member : ∀ i : Fin 13, (savedRegs[i.val]!, i.val) ∈ savedRegs.zipIdx := by decide +kernel
  have unique : ((savedRegs.zipIdx).map Prod.fst).Nodup := by decide +kernel
  have valid : ∀ cell ∈ savedRegs.zipIdx, cell.1 ≠ 2 ∧ cell.1 ≠ 0 := by decide +kernel
  exact reloads_register s _ _ (member i) unique valid

theorem returned_effect (s : CPU) :
    (returned s).pc = (s.mem.read64 (s.reg 2 + 512#64)) &&& ~~~(1#64) ∧
    (returned s).reg 2 = s.reg 2 + 624#64 ∧
    (returned s).reg 10 = s.reg 10 ∧ (returned s).mem = s.mem ∧
    ∀ i : Fin 13, (returned s).reg savedRegs[i.val]! =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (512 + 8 * i.val)) := by
  have sp : (run reloads s).reg 2 = s.reg 2 := fixed_regs (regs := [2#5]) (by decide +kernel) List.mem_cons_self
  have status : (run reloads s).reg 10 = s.reg 10 := fixed_regs (regs := [10#5,2#5]) (by decide +kernel) List.mem_cons_self
  have link := saves_read s ⟨0, by decide⟩
  have slot (i : Fin 13) : savedRegs[i.val]! ≠ 2 ∧ savedRegs[i.val]! ≠ 0 :=
    (show ∀ i : Fin 13, savedRegs[i.val]! ≠ 2 ∧ savedRegs[i.val]! ≠ 0 by decide +kernel) i
  have final (t : CPU) :
      (run release t).pc = t.reg 1 &&& ~~~1#64 ∧ (run release t).reg 2 = t.reg 2 + 624#64 ∧
      (∀ r, r ≠ 2 → (run release t).reg r = t.reg r) := by
    let u := (t.advance 4).put 2 (t.reg 2 + 624#64)
    have result : run release t = {u with pc := u.reg 1 &&& ~~~1#64} := rfl
    have const (r : Reg) (other : r ≠ 2) : u.reg r = t.reg r := by
      unfold u
      rw [reg_put, if_neg other, reg_advance]
      split
      · next zero => subst r; rfl
      · rfl
    rw [result]
    refine ⟨?_, ?_, const⟩
    · change u.reg 1 &&& ~~~1#64 = _
      rw [const 1 (by decide)]
    · change u.reg 2 = _
      unfold u
      rw [reg_put, if_neg (by decide : (2 : Reg) ≠ 0), if_pos rfl]
  obtain ⟨pc, stack, rest⟩ := final (run reloads s)
  unfold returned
  rw [epilogue_parts, run_append]
  refine ⟨?_, ?_, (rest 10 (by decide)).trans status, ?_, fun i => (rest _ (slot i).1).trans (saves_read s i)⟩
  · rw [pc]
    rw [show (run reloads s).reg 1 = s.mem.read64 (s.reg 2 + 512#64) from link]
  · rw [stack, sp]
  · rw [run_readonly_mem (ops := release) _ (by decide +kernel), run_readonly_mem (ops := reloads) _ (by decide +kernel)]

theorem Invocation.return_replay {base : Addr} (c : Invocation base) {s : CPU}
    {events : List (List Access)} (previous : NativePath base c.cpu events s)
    (pc : s.pc = base + 652#64) (sp : s.reg 2 = (entered c.cpu).reg 2) :
    NativePath base s (symbolicTrace epilogue s) (returned s) := by
  have images := previous.images c.images
  apply top_fragment (ops := epilogue) (by decide +kernel) pc (images.grants .top c.even)
  rw [epilogue_parts]
  have initial : accessGrants reloads s := by
    apply fixed_grants (regs := [2#5]) (by decide +kernel)
    intro i hit a h
    have shapes : reloads.all (fun j => ((operand j).map (fun x => decide
        (x.write = false ∧ x.base = 2#5 ∧ x.width = .double ∧
          x.offset.toNat % 8 = 0 ∧ x.offset.toNat + 8 ≤ 624))).getD false) = true := by decide +kernel
    have form := List.all_eq_true.mp shapes i hit
    simp only [h, Option.map_some, Option.getD_some] at form
    obtain ⟨read, baseReg, wide, align, fit⟩ := of_decide_eq_true form
    have location : a.access s =
        .read ((allocation c.cpu).base + BitVec.ofNat 64 (240 + a.offset.toNat)) .double := by
      simp only [Crypto.AES128CTR.RISCV64.DataOperand.access, read, Bool.false_eq_true, if_false,
        wide, baseReg, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      change Access.read (s.reg 2 + a.offset) .double = _
      rw [sp, c.local_base, BitVec.add_assoc]
    have raw := caller_region_read c.cpu.mem (allocation c.cpu) c.allocationValid c.stackRead 0 864 (by change 0 + 864 ≤ 864; decide)
    have held : c.cpu.mem.canRead (allocation c.cpu).base 864 = true := by simpa using raw
    have bytes := previous.readable _ _ held
    have stackAlign : (allocation c.cpu).base.toNat % 8 = 0 := by
      unfold allocation Crypto.HMACSHA256.stackRegion
      rw [BitVec.toNat_sub]
      have := c.stackAligned
      change (2^64 - 864 + (c.cpu.reg 2).toNat) % 2^64 % 8 = 0
      omega
    rw [location]
    exact InRegion.permitted_read ⟨240 + a.offset.toNat, by change _ + 8 ≤ _; omega, by change _ % 8 = 0; omega, rfl⟩ stackAlign bytes
  exact accessGrants_append.mpr ⟨initial, by exact ⟨rfl, rfl, trivial⟩⟩

end Crypto.X25519.Ladder.RISCV64
