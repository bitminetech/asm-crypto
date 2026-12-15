import Proofs.Secp256k1PublicKey.Arithmetic

namespace Crypto.Secp256k1.PublicKey

theorem sec1_tag (w : Crypto.P256.ModAdd.Words) (y : Nat) (h : w.value = y) :
    ((w.low &&& 1#64) + 2#64).setWidth 8 = (UInt8.ofNat (2 + y % 2)).toBitVec := by
  have odd : (w.low &&& 1#64).toNat = y % 2 := by
    have a : (w.low &&& 1#64).toNat = w.low.toNat % 2 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [a, ← h]
    simp only [Crypto.P256.ModAdd.Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
    omega
  change _ = BitVec.ofNat 8 (2 + y % 2)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, odd, BitVec.toNat_ofNat]
  omega

end Crypto.Secp256k1.PublicKey
