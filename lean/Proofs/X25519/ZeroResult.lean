import Reference.X25519Canonical
import Proofs.Ed25519Freeze.WordReduction

namespace Crypto.X25519

open Crypto.X25519.Add (Words)
open Crypto.Ed25519.Freeze (reduceWords)
open EthLib.Base.ByteOrder (ofLE)

def zeroProbe (w : Words) : BitVec 64 := (w.low ||| w.midLow) ||| (w.midHigh ||| w.high)

theorem zeroProbe_eq_zero (w : Words) :
    zeroProbe w = 0#64 ↔ ofLE w.bytes = 0 := by
  unfold zeroProbe
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff,
    Crypto.X25519.Add.ofLE_words]
  constructor
  · intro ⟨⟨low, midLow⟩, ⟨midHigh, high⟩⟩
    simp [Words.value, low, midLow, midHigh, high]
  · intro h
    have packed := h
    simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow] at packed
    have limb_zero {limb : BitVec 64} (zero : limb.toNat = 0) : limb = 0#64 :=
      BitVec.eq_of_toNat_eq zero
    exact ⟨⟨limb_zero (by omega), limb_zero (by omega)⟩,
      ⟨limb_zero (by omega), limb_zero (by omega)⟩⟩

theorem reduced_probe_is_zero (w : Words) :
    zeroProbe (reduceWords w) = 0#64 ↔ ofLE w.bytes % Crypto.X25519.Add.modulus = 0 := by
  rw [zeroProbe_eq_zero]
  have canonical : ofLE (reduceWords w).bytes = ofLE w.bytes % Crypto.X25519.Add.modulus :=
    Crypto.Ed25519.Freeze.canonical_words w
  rw [canonical]

theorem reference_of_result {scalar u : Crypto.X25519.Add.FieldElement} {w : Words}
    (coordinate : canonicalCoordinate (ofLE w.bytes) = sharedCoordinate scalar u) :
    (if zeroProbe (reduceWords w) = 0#64 then none else some (reduceWords w).bytes) =
      reference scalar u := by
  have fits := EthLib.Base.ByteOrder.ofLE_lt w.bytes
  have canonical : ofLE (reduceWords w).bytes = sharedCoordinate scalar u :=
    (Crypto.Ed25519.Freeze.canonical_words w).trans ((canonical_correct _ fits).symm.trans coordinate)
  have probes : zeroProbe (reduceWords w) = 0#64 ↔ sharedCoordinate scalar u = 0 := by
    rw [zeroProbe_eq_zero, canonical]
  have encoding : (reduceWords w).bytes = EthLib.Base.ByteOrder.toLE 32 (sharedCoordinate scalar u) := by
    rw [← canonical, EthLib.Base.ByteOrder.toLE_ofLE]
  rw [encoding, reference]
  simp only [probes]

end Crypto.X25519
