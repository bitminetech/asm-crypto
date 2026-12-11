import Reference.Ed25519PointEncode
import Reference.Ed25519FePow
import Reference.Ed25519FreezeRFC
import Proofs.Ed25519PublicKey.PointEncoding

namespace Crypto.Ed25519.PointEncode

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.Ed25519.PublicKey (PointWords setSignBit)
open Crypto.X25519.Add (Words)

def fields (p : PointBytes) : PointWords :=
  ⟨coordinate p 0, coordinate p 1, coordinate p 2, coordinate p 3⟩

/-- Bridge the earlier point arithmetic's field representatives to the RFC specification. -/
theorem reference_matches (p : PointBytes) :
    (reference p).2 = Crypto.Ed25519.PublicKey.encode (fields p).point := by
  unfold reference affine encodeAffine Crypto.Ed25519.PublicKey.encode
  have inv (z : Nat) :
      Crypto.Ed25519.PublicKey.inverse z = z ^ (prime - 2) % prime := by
    exact Crypto.X25519.Invert.powerRounds_correct z 255 (prime - 2) (by decide)
  rw [inv]
  rfl

theorem packed_result {p : PointBytes} (calls : Crypto.Ed25519.PublicKey.EncodingCalls (fields p)) :
    (setSignBit calls.canonicalX calls.canonicalY).bytes = (reference p).2 := by
  rw [reference_matches]
  exact calls.result

def inverseExponent : Encoding := toLE 32 (prime - 2)

theorem inverseExponent_value : ofLE inverseExponent = Crypto.X25519.Invert.exponent := by
  rw [inverseExponent, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  · rfl
  · decide

theorem field_results {p : PointBytes} {inverse x y : Encoding} {canonicalX canonicalY : Words}
    (pow : inverse = Crypto.Ed25519.FePow.foldedReference (coordinate p 2) inverseExponent)
    (mulX : x = Crypto.Ed25519.FeMul.reference (coordinate p 0) inverse)
    (mulY : y = Crypto.Ed25519.FeMul.reference (coordinate p 1) inverse)
    (freezeX : canonicalX.bytes = Crypto.Ed25519.Freeze.rfcFreeze x)
    (freezeY : canonicalY.bytes = Crypto.Ed25519.Freeze.rfcFreeze y) :
    (setSignBit canonicalX canonicalY).bytes = (reference p).2 := by
  refine packed_result (p := p) {
    reciprocal := inverse
    rawX := x
    rawY := y
    canonicalX := canonicalX
    canonicalY := canonicalY
    power := ?_
    mulX := ?_
    mulY := ?_
    freezeX := ?_
    freezeY := ?_
  }
  · have chain := Crypto.Ed25519.FePow.foldedRounds_chain (coordinate p 2) 255 (ofLE inverseExponent)
    rw [inverseExponent_value] at chain
    rwa [pow, Crypto.Ed25519.FePow.foldedReference, inverseExponent_value]
  · rw [mulX]
    exact Crypto.Ed25519.FeMul.reference_rfc _ _
  · rw [mulY]
    exact Crypto.Ed25519.FeMul.reference_rfc _ _
  · rw [← Crypto.X25519.Add.ofLE_words, freezeX]
    exact Crypto.Ed25519.Freeze.rfcFreeze_value x
  · rw [← Crypto.X25519.Add.ofLE_words, freezeY]
    exact Crypto.Ed25519.Freeze.rfcFreeze_value y

end Crypto.Ed25519.PointEncode
