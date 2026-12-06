import Proofs.SHA512Block.RISCV64SeedLengthLoop

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside address_delta)

theorem littleSeedLength_bytes (s : CPU) (i : Fin 16) :
    (littleSeedLength s 8).read8 (s.reg 28#5 + BitVec.ofNat 64 i.val) =
      (if i.val = 9 then 1#8 else 0#8) := by
  fin_cases i <;> simp (config := {decide := true}) [littleSeedLength, storeLengthOctets,
    read8_write8, BitVec.add_assoc]

theorem littleSeedLength_outside (s : CPU) (n : Nat) (bound : n ≤ 8) (p : Addr)
    (outside : 16 ≤ (p - s.reg 28#5).toNat) :
    (littleSeedLength s n).cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have different : ∀ k : Nat, k < 16 → p ≠ s.reg 28#5 + BitVec.ofNat 64 k := by
      intro k size eq
      rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)] at outside
      omega
    have first := different n (by omega)
    have second : p ≠ s.reg 28#5 + BitVec.ofNat 64 n + 8#64 := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact different _ (by omega)
    unfold littleSeedLength storeLengthOctets
    exact (cells_write8_outside _ _ _ _ second).trans
      ((cells_write8_outside _ _ _ _ first).trans (ih (by omega)))

end Crypto.SHA512Block.RISCV64
