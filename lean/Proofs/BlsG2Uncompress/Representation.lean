import Reference.BlsG2Uncompress
import Reference.BlsG2Double
import Proofs.BlsFp2Sqrt.Montgomery

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512
namespace Crypto.BlsG2Uncompress

open BlsFp6Mul (fromFp fromFp2 toFp2)
open BlsG2Double (decode representative)
open BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

theorem field_value (a : Fp) : ofLE (toLE 48 (fromFp a)) = fromFp a := by
  rw [ofLE_toLE, Nat.mod_eq_of_lt]
  exact a.lt.trans (by decide +kernel : modulus < 256 ^ 48)

theorem coordinate_value (a : Fp2) : representative (coordinate a) = fromFp2 a :=
  by simp only [representative, coordinate, fromFp2, field_value]

theorem coordinate_valid (a : Fp2) : BlsG2Neg.ValidCoordinate (coordinate a) := by
  unfold BlsG2Neg.ValidCoordinate BlsFpNeg.Valid coordinate
  simp only [field_value]
  exact ⟨a.c0.lt, a.c1.lt⟩

theorem invert_coordinate (a : Fp2) : toFp2 (representative (coordinate a)) = a := by
  rw [coordinate_value]
  simp only [toFp2, fromFp2, BlsFp2Sqrt.roundtrip]

theorem decode_encode (p : G2) : decode (encodePoint p) = p := by
  simp only [decode, encodePoint, invert_coordinate]

theorem canonical (p : G2) : BlsG2Neg.Valid (encodePoint p) :=
  ⟨coordinate_valid _, coordinate_valid _, coordinate_valid _⟩

theorem output_valid {b : Input} {p : BlsG2Neg.Point}
    (ok : reference b = some p) : BlsG2Neg.Valid p := by
  obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact canonical q

#print axioms decode_encode
#print axioms output_valid
end Crypto.BlsG2Uncompress
