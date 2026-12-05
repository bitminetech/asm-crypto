import Reference.BlsFp2SignBit
import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFp2SignBit

open Crypto.BlsFpNeg (Words modulus ofLE_words)
open EthLib.Base.ByteOrder (ofLE)

theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ ofLE w.bytes = 0 := by
  rw [ofLE_words]
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem select_word (low high : Words) (validLow : low.value < modulus) (validHigh : high.value < modulus) :
    (if high.orReduce = 0 then Crypto.BlsFpSignBit.reference low.bytes
       else Crypto.BlsFpSignBit.reference high.bytes) = reference low.bytes high.bytes := by
  have expected := reference_select low.bytes high.bytes (by rwa [ofLE_words]) (by rwa [ofLE_words])
  by_cases z : ofLE high.bytes = 0
  · rw [if_pos ((zero_reduce high).mpr z), expected, if_pos z]
  · rw [if_neg (fun allZero => z ((zero_reduce high).mp allZero)), expected, if_neg z]

theorem xor_select (a b mask : BitVec 64) (zero : mask = 0#64 ∨ mask = -1#64) :
    b ^^^ ((a ^^^ b) &&& mask) = if mask = 0#64 then b else a := by
  rcases zero with rfl | rfl
  · simp
  · have nonzero : (-1#64 : BitVec 64) ≠ 0#64 := by decide +kernel
    have ones : (-1#64 : BitVec 64) = BitVec.allOnes 64 := by decide +kernel
    rw [if_neg nonzero, ones, BitVec.and_allOnes, BitVec.xor_comm a b, ← BitVec.xor_assoc,
      BitVec.xor_self, BitVec.zero_xor]

end Crypto.BlsFp2SignBit
