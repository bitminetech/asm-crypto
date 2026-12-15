import Proofs.Secp256k1LiftX.Plan

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.ModAdd (Words B)

def sameParity (low tag : BitVec 64) := !((low ^^^ tag).getLsbD 0)

private theorem low_bit (w : Words) : w.low.getLsbD 0 = w.value.testBit 0 := by
  change w.low.toNat.testBit 0 = _
  rw [Nat.testBit_zero,Nat.testBit_zero]
  have e : w.value % 2 = w.low.toNat % 2 := by
    simp only [Words.value,B,Nat.reducePow]
    omega
  rw [e]

theorem sameParity_word (w : Words) (tag : BitVec 8) :
    sameParity w.low (tag.setWidth 64) = matching (UInt8.ofBitVec tag) w.value := by
  have b : (tag.setWidth 64).getLsbD 0 = decide (tag.toNat % 2 = 1) := by
    change (tag.setWidth 64).toNat.testBit 0 = _
    rw [Nat.testBit_zero,BitVec.toNat_setWidth]
    congr 2
    omega
  change sameParity w.low (tag.setWidth 64) = decide (w.value % 2 = tag.toNat % 2)
  rw [sameParity,BitVec.getLsbD_xor,low_bit,Nat.testBit_zero,b]
  by_cases a : w.value % 2 = 1 <;> by_cases c : tag.toNat % 2 = 1 <;>
    simp [a,c,show w.value % 2 = tag.toNat % 2 ↔ (w.value % 2 = 1 ↔ tag.toNat % 2 = 1) by omega] <;> omega

end Crypto.Secp256k1.LiftX
