import Reference.P256PublicKey
import Proofs.KzgFrFromBytes.Compare

namespace Crypto.P256.PublicKey

open Crypto.P256.ModAdd (Words B subLimbs)

def orderWords : Words :=
  ⟨0xf3b9cac2fc632551#64, 0xbce6faada7179e84#64, 0xffffffffffffffff#64, 0xffffffff00000000#64⟩

theorem orderWords_value : orderWords.value = order := by decide +kernel

def limbOr (x : Words) := x.low ||| x.midLow ||| x.midHigh ||| x.high

theorem limbOr_zero (x : Words) : limbOr x = 0#64 ↔ x.value = 0 := by
  simp only [limbOr, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, BitVec.toNat_zero]
  simp only [Words.value, B, Nat.reducePow]
  omega

theorem accept_limbs (x : Words) :
    ((limbOr x != 0#64) && (subLimbs x orderWords).2) = valid x.value := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, valid, decide_eq_true_eq, Crypto.Kzg.FrFromBytes.borrow_limbs,
    orderWords_value, ne_eq, limbOr_zero, Nat.pos_iff_ne_zero]

theorem derive_rejects_zero : derive 0 = none := by
  simp [derive, valid]

theorem derive_rejects_above_order {scalar : Nat} (large : order ≤ scalar) : derive scalar = none := by
  simp [derive, valid, Nat.not_lt.mpr large]

end Crypto.P256.PublicKey
