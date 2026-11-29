import EthLib.Cryptography.Hash.Keccak

namespace Crypto.Keccak256

open EthLib.Cryptography.Hash.Keccak (rotl)

theorem extr_same_lane (x : BitVec 64) (n : Nat) (bound : n < 64) :
    (((x ++ x) >>> n).truncate 64) = x.rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight_of_lt bound, hi, decide_true, Bool.true_and]
  by_cases h : i < 64 - n
  · simp [h, show n + i < 64 by omega]
  · simp [h, show ¬ n + i < 64 by omega, show n + i - 64 = i - (64 - n) by omega]

theorem rotateRight_lane (x : BitVec 64) (n : Nat) (bound : n < 64) :
    x.rotateRight n = x.rotateLeft ((64 - n) % 64) := by
  by_cases zero : n = 0
  · subst n
    simp [BitVec.rotateRight_def, BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero (Nat.le_refl 64)]
  have right : 64 - n < 64 := by omega
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt right, BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt right, show 64 - (64 - n) = n by omega]
  exact BitVec.or_comm _ _

theorem rotateLeft_lane (x : BitVec 64) (n : Nat) (bound : n < 64) :
    UInt64.ofBitVec (x.rotateLeft n) = rotl (UInt64.ofBitVec x) n.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change x.rotateLeft n =
    (x <<< (n.toUInt64 % 64).toBitVec.toNat) |||
      (x >>> (((64 : UInt64) - n.toUInt64) % 64).toBitVec.toNat)
  have small : n < UInt64.size := by change n < 2 ^ 64; omega
  have value : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' small
  have order : n.toUInt64 ≤ (64 : UInt64) := by
    rw [UInt64.le_iff_toNat_le, value]
    exact Nat.le_of_lt bound
  have high : ((64 : UInt64) - n.toUInt64).toNat = 64 - n := by
    rw [UInt64.toNat_sub_of_le _ _ order, value]
    rfl
  rw [BitVec.rotateLeft_def]
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_mod, value, high, show (64 : UInt64).toNat = 64 from rfl,
    Nat.mod_eq_of_lt bound]
  by_cases zero : n = 0
  · subst n
    simp [BitVec.ushiftRight_eq_zero (Nat.le_refl 64)]
  rw [Nat.mod_eq_of_lt (show 64 - n < 64 by omega)]

end Crypto.Keccak256
