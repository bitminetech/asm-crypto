import Proofs.SHA512Block.RISCV64SeedCopy

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside byte128_address_inj address_delta)

structure TailCopyPrefix (s out : CPU) (total n : Nat) : Prop where
  pc : out.pc = s.pc
  count : out.reg 6#5 = BitVec.ofNat 64 (total - n)
  source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n
  target : out.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 n
  copied : ∀ i < n, out.mem.read8 (s.reg 7#5 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - s.reg 7#5).toNat → out.mem.cells p = s.mem.cells p
  regs : ∀ r : Reg, r ≠ 6#5 → r ≠ 7#5 → r ≠ 9#5 → r ≠ 28#5 → out.reg r = s.reg r

private theorem afterSeedByte_keeps (s : CPU) (r : Reg)
    (count : r ≠ 6#5) (dst : r ≠ 7#5) (src : r ≠ 9#5) (tmp : r ≠ 28#5) :
    (afterSeedByte s).reg r = s.reg r := by
  unfold afterSeedByte
  rw [Crypto.RISCV64.reg_put, if_neg count, Crypto.RISCV64.reg_put, if_neg dst,
    Crypto.RISCV64.reg_put, if_neg src, Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg tmp]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

private theorem afterSeedByte_count (s : CPU) : (afterSeedByte s).reg 6#5 = s.reg 6#5 - 1#64 := by
  simp (config := {decide := true}) [afterSeedByte]

private theorem afterSeedByte_pointers (s : CPU) :
    (afterSeedByte s).reg 9#5 = s.reg 9#5 + 1#64 ∧
      (afterSeedByte s).reg 7#5 = s.reg 7#5 + 1#64 := by
  simp (config := {decide := true}) [afterSeedByte]

theorem runTailCopy_result (s : CPU) (total : Nat) (fit : total ≤ 128)
    (initial : s.reg 6#5 = BitVec.ofNat 64 total)
    (disjoint : ∀ i < total, total ≤ (s.reg 9#5 + BitVec.ofNat 64 i - s.reg 7#5).toNat)
    (n : Nat) (bound : n ≤ total) : TailCopyPrefix s (runSeedCopy s n) total n := by
  have arithmetic (k : Nat) (before : k < total) :
      BitVec.ofNat 64 (total - k) ≠ 0#64 ∧
      BitVec.ofNat 64 (total - k) - 1#64 = BitVec.ofNat 64 (total - (k + 1)) := by
    constructor
    · intro zero
      have h := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total - k < 2 ^ 64)] at h
      change total - k = 0 at h
      omega
    · rw [show total - k = (total - (k + 1)) + 1 by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
  induction n with
  | zero =>
    refine ⟨rfl, initial, ?_, ?_, fun _ impossible => by omega, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    all_goals simp [runSeedCopy]
  | succ n ih =>
    let mid := runSeedCopy s n
    have kept := ih (by omega)
    have remaining : mid.reg 6#5 ≠ 0#64 := by
      rw [show mid.reg 6#5 = _ from kept.count]
      exact (arithmetic n (by omega)).1
    change TailCopyPrefix s (execute seedCopyCycle mid) total (n + 1)
    rw [seedCopyCycle_effect mid remaining]
    have shift := afterSeedByte_pointers mid
    have mem : (afterSeedByte mid).mem = mid.mem.write8 (s.reg 7#5 + BitVec.ofNat 64 n)
        (mid.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 n)) := by
      change mid.mem.write8 (mid.reg 7#5) (mid.mem.read8 (mid.reg 9#5)) = _
      rw [show mid.reg 7#5 = _ from kept.target, show mid.reg 9#5 = _ from kept.source]
    refine ⟨kept.pc, ?_, ?_, ?_, ?_, ?_, fun r a b c d => (afterSeedByte_keeps mid r a b c d).trans
      (kept.regs r a b c d)⟩
    · rw [afterSeedByte_count, show mid.reg 6#5 = _ from kept.count]
      exact (arithmetic n (by omega)).2
    · rw [shift.1, show mid.reg 9#5 = _ from kept.source, BitVec.add_assoc, BitVec.ofNat_add]
    · rw [shift.2, show mid.reg 7#5 = _ from kept.target, BitVec.add_assoc, BitVec.ofNat_add]
    · intro i hi
      rw [mem, read8_write8]
      by_cases last : i = n
      · subst i
        rw [if_pos rfl]
        exact Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _ ((by omega : n ≤ total).trans (disjoint _ (by omega))))
      · have distinct : s.reg 7#5 + BitVec.ofNat 64 i ≠ s.reg 7#5 + BitVec.ofNat 64 n :=
          fun equal => last ((byte128_address_inj (s.reg 7#5) ⟨i, by omega⟩ ⟨n, by omega⟩).mp equal)
        rw [if_neg distinct]
        exact kept.copied i (by omega)
    · intro p outside
      have distinct : p ≠ s.reg 7#5 + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [mem]
      exact (cells_write8_outside _ _ _ _ distinct).trans (kept.outside p (by omega))

end Crypto.SHA512OneShot.RISCV64
