import Reference.BlsFp2Neg
import Reference.BlsFp2NegStandard
import EthLib.Cryptography.Bls.G2

namespace Crypto.BlsG2Neg

open EthLib.Base.ByteOrder (ofLE)
open Crypto.BlsFp2Add (Element)

/-- The three 96-byte quadratic-extension coordinates in the documented
    G2 memory layout, with the constant coefficient first in each coordinate. -/
structure Point where
  x : Element
  y : Element
  z : Element

def ValidCoordinate (a : Element) : Prop :=
  Crypto.BlsFpNeg.Valid a.c0 ∧ Crypto.BlsFpNeg.Valid a.c1

def Valid (p : Point) : Prop :=
  ValidCoordinate p.x ∧ ValidCoordinate p.y ∧ ValidCoordinate p.z

/-- On Jacobian coordinates, negation preserves X and Z and negates Y. -/
def reference (p : Point) : Element × (Nat × Nat) × Element :=
  (p.x, Crypto.BlsFp2Neg.reference p.y, p.z)

def Result (input output : Point) : Prop :=
  (output.x, (ofLE output.y.c0, ofLE output.y.c1), output.z) = reference input

open EthLib.Cryptography.Bls (Fp2 G2)
open Crypto.BlsFp2NegStandard (toFp fromFp)

def decodeCoordinate (a : Element) : Fp2 :=
  ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩

def decode (p : Point) : G2 := ⟨decodeCoordinate p.x, decodeCoordinate p.y, decodeCoordinate p.z⟩

def encodeCoordinate (a : Fp2) : Nat × Nat := (fromFp a.c0, fromFp a.c1)

/-- Pinned EthLib negation on the given Jacobian representative, including Z = 0. -/
def ethlibReference (p : Point) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  let r : G2 := EthLib.Cryptography.Bls.G2.neg (decode p)
  (encodeCoordinate r.x, encodeCoordinate r.y, encodeCoordinate r.z)

def representatives (a : Element) : Nat × Nat := (ofLE a.c0, ofLE a.c1)

def EthLibResult (input output : Point) : Prop :=
  (representatives output.x, representatives output.y, representatives output.z) = ethlibReference input

set_option exponentiation.threshold 384 in
private theorem fp_roundtrip (n : Nat) (canonical : n < Crypto.BlsFpNeg.modulus) :
    fromFp (toFp n) = n := by
  have fits : n < 2 ^ (32 * 12) := Nat.lt_trans canonical (by decide +kernel)
  change EthLib.Cryptography.Montgomery.Limbs.val
    (EthLib.Cryptography.Montgomery.Limbs.ofNat (n % Crypto.BlsFpNeg.modulus) :
      EthLib.Cryptography.Montgomery.Limbs.T 12) = n
  rw [Nat.mod_eq_of_lt canonical, EthLib.Cryptography.Montgomery.Limbs.val_ofNat, Nat.mod_eq_of_lt fits]

private theorem coordinate_roundtrip (a : Element) (valid : ValidCoordinate a) :
    encodeCoordinate (decodeCoordinate a) = representatives a :=
  Prod.ext (fp_roundtrip _ valid.1) (fp_roundtrip _ valid.2)

theorem reference_eq_ethlib (p : Point) (valid : Valid p) :
    (representatives p.x, Crypto.BlsFp2Neg.reference p.y, representatives p.z) = ethlibReference p := by
  change (_, _, _) = (encodeCoordinate (decodeCoordinate p.x),
    Crypto.BlsFp2NegStandard.ethlibReference p.y, encodeCoordinate (decodeCoordinate p.z))
  rw [coordinate_roundtrip _ valid.1, coordinate_roundtrip _ valid.2.2]
  rw [← Crypto.BlsFp2NegStandard.reference_eq_ethlib p.y valid.2.1.1 valid.2.1.2]
  rfl

theorem result_eq_ethlib {input output : Point} (valid : Valid input) (result : Result input output) :
    EthLibResult input output := by
  exact (congrArg (fun r : Element × (Nat × Nat) × Element =>
    (representatives r.1, r.2.1, representatives r.2.2)) result).trans (reference_eq_ethlib input valid)

theorem result_of_coordinates {input output : Point}
    (x : output.x = input.x)
    (y : (ofLE output.y.c0, ofLE output.y.c1) = Crypto.BlsFp2Neg.reference input.y)
    (z : output.z = input.z) : Result input output := by
  unfold Result reference
  rw [x, y, z]

theorem output_canonical {input output : Point} (valid : Valid input) (result : Result input output) :
    Valid output := by
  have x := congrArg Prod.fst result
  have y0 := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.1.1) result
  have y1 := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.1.2) result
  have z := congrArg (fun p : Element × (Nat × Nat) × Element => p.2.2) result
  change output.x = input.x at x
  change ofLE output.y.c0 = Crypto.BlsFpNeg.reference input.y.c0 at y0
  change ofLE output.y.c1 = Crypto.BlsFpNeg.reference input.y.c1 at y1
  change output.z = input.z at z
  refine ⟨by rw [x]; exact valid.1, ⟨?_, ?_⟩, by rw [z]; exact valid.2.2⟩
  · simpa only [Crypto.BlsFpNeg.Valid, y0] using Crypto.BlsFpNeg.reference_canonical input.y.c0
  · simpa only [Crypto.BlsFpNeg.Valid, y1] using Crypto.BlsFpNeg.reference_canonical input.y.c1

end Crypto.BlsG2Neg
