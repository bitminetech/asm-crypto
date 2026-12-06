import Proofs.SHA512Block.RISCV64SeedZeroPad

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside byte128_address_inj address_delta)
open Crypto.SHA512Block.RISCV64

structure ZeroPadPrefix (s out : CPU) (start n : Nat) : Prop where
  pc : out.pc = s.pc
  index : out.reg 5#5 = BitVec.ofNat 64 (start + n)
  buffer : out.reg 18#5 = s.reg 18#5
  limit : out.reg 28#5 = s.reg 28#5
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5
  zeroed : ∀ i, start ≤ i → i < start + n → out.mem.read8 (s.reg 18#5 + BitVec.ofNat 64 i) = 0#8
  outside : ∀ p, (p - s.reg 18#5).toNat < start ∨ start + n ≤ (p - s.reg 18#5).toNat →
    out.mem.cells p = s.mem.cells p

private theorem afterZeroByte_pointers (s : CPU) :
    (afterZeroByte s).reg 5#5 = s.reg 5#5 + 1#64 ∧
      (afterZeroByte s).reg 18#5 = s.reg 18#5 ∧
      (afterZeroByte s).reg 28#5 = s.reg 28#5 := by
  simp (config := {decide := true}) [afterZeroByte]

private theorem afterZeroByte_frame (s : CPU) :
    (afterZeroByte s).reg 8#5 = s.reg 8#5 ∧
      (afterZeroByte s).reg 9#5 = s.reg 9#5 ∧ (afterZeroByte s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [afterZeroByte]

theorem runZeroPad_result (s : CPU) (start limit n : Nat)
    (first : s.reg 5#5 = BitVec.ofNat 64 start) (stop : s.reg 28#5 = BitVec.ofNat 64 limit)
    (bound : start + n ≤ limit) (fits : limit ≤ 128) :
    ZeroPadPrefix s (runSeedZeroPad s n) start n := by
  induction n with
  | zero => exact ⟨rfl, first, rfl, rfl, rfl, rfl, rfl, fun _ a b => False.elim (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    let mid := runSeedZeroPad s n
    have kept := ih (by omega)
    have stillPadding : mid.reg 5#5 < mid.reg 28#5 := by
      rw [show mid.reg 5#5 = _ from kept.index, show mid.reg 28#5 = _ from kept.limit, stop,
        BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + n < 2 ^ 64)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : limit < 2 ^ 64)]
      omega
    change ZeroPadPrefix s (execute seedPadCycle mid) start (n + 1)
    rw [seedPadCycle_effect mid stillPadding]
    have ptr := afterZeroByte_pointers mid
    have store : (afterZeroByte mid).mem = mid.mem.write8 (s.reg 18#5 + BitVec.ofNat 64 (start + n)) 0#8 := by
      change mid.mem.write8 (mid.reg 18#5 + mid.reg 5#5) 0#8 = _
      rw [show mid.reg 5#5 = _ from kept.index, show mid.reg 18#5 = _ from kept.buffer]
    have frame := afterZeroByte_frame mid
    refine ⟨kept.pc, ?_, ptr.2.1.trans kept.buffer, ptr.2.2.trans kept.limit,
      frame.1.trans kept.context, frame.2.1.trans kept.output, frame.2.2.trans kept.stack, ?_, ?_⟩
    · rw [ptr.1, show mid.reg 5#5 = _ from kept.index, ← BitVec.ofNat_add (start + n) 1, Nat.add_assoc]
    · intro i low hi
      rw [store, read8_write8]
      by_cases same : i = start + n
      · subst i
        rw [if_pos rfl]
      · have distinct : s.reg 18#5 + BitVec.ofNat 64 i ≠ s.reg 18#5 + BitVec.ofNat 64 (start + n) := by
          exact fun equal => same ((byte128_address_inj (s.reg 18#5) ⟨i, by omega⟩ ⟨start + n, by omega⟩).mp equal)
        rw [if_neg distinct]
        exact kept.zeroed _ low (by omega)
    · intro p outside
      rw [store]
      have distinct : p ≠ s.reg 18#5 + BitVec.ofNat 64 (start + n) := by
        intro equal
        rw [equal, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + n < 2 ^ 64)] at outside
        omega
      exact (cells_write8_outside _ _ _ _ distinct).trans (kept.outside p (by omega))

end Crypto.SHA512OneShot.RISCV64
