import Proofs.Ed25519PublicKey.PointArithmetic
import Proofs.X25519Add.FieldLayout
import Std.Tactic.BVDecide

namespace Crypto.Ed25519.PublicKey

open Crypto.X25519.Add (FieldElement Words modulus ofLE_words)
open Crypto.X25519.Mul (RepresentsProduct productReference)
open Crypto.X25519.Invert (ProductChain powerRounds powerRounds_correct exponent)
open EthLib.Base.ByteOrder (ofLE toLE)

structure EncodingCalls (p : PointWords) where
  reciprocal : FieldElement
  rawX : FieldElement
  rawY : FieldElement
  canonicalX : Words
  canonicalY : Words
  power : ProductChain p.z 255 exponent reciprocal
  mulX : RepresentsProduct p.x reciprocal rawX
  mulY : RepresentsProduct p.y reciprocal rawY
  freezeX : canonicalX.value = residue rawX
  freezeY : canonicalY.value = residue rawY

def setSignBit (x y : Words) : Words :=
  {y with high := y.high ||| (x.low <<< (63 : Nat))}

private theorem bitValue (lo : BitVec 64) :
    (lo <<< (63 : Nat)).toNat = lo.toNat % 2 * 2 ^ 63 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem topBitOr (y x : BitVec 64) (fit : y < 0x8000000000000000#64) :
    y ||| (x <<< (63 : Nat)) = y + (x <<< (63 : Nat)) := by
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  have bound : y.toNat < 2 ^ 63 := fit
  have high : y.getLsbD 63 = false := by
    rw [← show y.msb = y.getLsbD 63 from BitVec.msb_eq_getLsbD_last y, BitVec.msb_eq_decide]
    change decide (2 ^ 63 ≤ y.toNat) = false
    exact decide_eq_false (Nat.not_le_of_gt bound)
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  by_cases low : i < 63
  · simp [low]
  · have hi : i = 63 := by omega
    subst i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, high, Bool.false_and]

private theorem setSignBit_value (x y : Words) (fit : y.value < modulus) :
    (setSignBit x y).value = y.value + x.value % 2 * 2 ^ 255 := by
  have high : y.high.toNat < 2 ^ 63 := by
    have h : y.value < 2 ^ 255 - 19 := fit
    simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow] at h
    omega
  have fitNat : (y.high + (x.low <<< (63 : Nat))).toNat =
      y.high.toNat + x.low.toNat % 2 * 2 ^ 63 := by
    rw [BitVec.toNat_add, bitValue, Nat.mod_eq_of_lt]
    omega
  simp only [setSignBit, Words.value, topBitOr y.high x.low high, fitNat,
    Crypto.X25519.Add.B, Nat.reducePow]
  omega

private theorem reciprocal_value {p : PointWords} (calls : EncodingCalls p) :
    residue calls.reciprocal = inverse p.point.z := by
  have h : residue p.z ≡ ofLE p.z [MOD modulus] := Nat.mod_mod _ _
  have baseChanged := h.pow exponent
  have computed := powerRounds_correct (residue p.z) 255 exponent (by decide +kernel)
  change residue calls.reciprocal = powerRounds (residue p.z) 255 exponent % modulus
  exact calls.power.correct.trans (baseChanged.symm.trans computed.symm)

theorem EncodingCalls.result {p : PointWords} (calls : EncodingCalls p) :
    (setSignBit calls.canonicalX calls.canonicalY).bytes = encode p.point := by
  have normalize {a b out : FieldElement} (h : RepresentsProduct a b out) :
      residue out = times (residue a) (residue b) := h.trans (Nat.mul_mod _ _ _)
  have x : calls.canonicalX.value = times p.point.x (inverse p.point.z) := by
    rw [calls.freezeX, normalize calls.mulX, reciprocal_value calls]
    rfl
  have y : calls.canonicalY.value = times p.point.y (inverse p.point.z) := by
    rw [calls.freezeY, normalize calls.mulY, reciprocal_value calls]
    rfl
  have fit : calls.canonicalY.value < modulus :=
    calls.freezeY ▸ Nat.mod_lt _ (by decide +kernel)
  rw [encode, ← x, ← y, ← setSignBit_value _ _ fit, ← ofLE_words]
  exact (EthLib.Base.ByteOrder.toLE_ofLE _).symm

end Crypto.Ed25519.PublicKey
