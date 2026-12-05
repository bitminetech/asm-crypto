import Proofs.ModularAdd.LimbArithmetic

namespace Crypto.P256.ModPow

open Crypto.P256.ModAdd (Words B)

def limbAt (w : Words) : Nat → BitVec 64
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem words_value (w : Words) :
    (w.high ++ w.midHigh ++ w.midLow ++ w.low).toNat = w.value := by
  repeat' rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  simp only [Words.value, B, Nat.reducePow]
  omega

theorem exponent_bit (w : Words) (bit : Fin 256) :
    (limbAt w (bit.val / 64)).getLsbD (bit.val % 64) = w.value.testBit bit.val := by
  rw [← words_value]
  change _ = (w.high ++ w.midHigh ++ w.midLow ++ w.low).getLsbD bit.val
  simp only [BitVec.getLsbD_append]
  by_cases one : bit.val < 64
  · have idx : bit.val / 64 = 0 := by omega
    have residue : bit.val % 64 = bit.val := Nat.mod_eq_of_lt one
    simp [one, idx, residue, limbAt]
  · by_cases two : bit.val < 128
    · have idx : bit.val / 64 = 1 := by omega
      have residue : bit.val % 64 = bit.val - 64 := by omega
      simp [one, show bit.val - 64 < 64 by omega, idx, residue, limbAt]
    · by_cases three : bit.val < 192
      · have idx : bit.val / 64 = 2 := by omega
        have residue : bit.val % 64 = bit.val - 64 - 64 := by omega
        simp [one, show ¬bit.val - 64 < 64 by omega, show bit.val - 64 - 64 < 64 by omega,
          idx, residue, limbAt]
      · have idx : bit.val / 64 = 3 := by have := bit.isLt; omega
        have residue : bit.val % 64 = bit.val - 64 - 64 - 64 := by have := bit.isLt; omega
        simp [one, show ¬bit.val - 64 < 64 by omega, show ¬bit.val - 64 - 64 < 64 by omega,
          idx, residue, limbAt]

end Crypto.P256.ModPow

namespace Crypto.P256.ModPow

theorem next_index (i : Nat) (positive : 0 < i) :
    BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i - 1) := by
  have step : i = (i - 1) + 1 := by omega
  conv_lhs => rw [step, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Crypto.P256.ModPow
