import Proofs.BlsG2Uncompress.Parser
import Proofs.BlsG2Uncompress.Representation
import Reference.BlsFpFromBytes
import Reference.BlsFp2SquareStandard
import Reference.BlsFp2MulStandard
import Reference.BlsFp2AddStandard
import Reference.BlsFp2SignBit
import Reference.BlsFp2NegStandard

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 512
namespace Crypto.BlsG2Uncompress

open BlsFpNeg (FieldElement modulus)
open BlsFp2Add (Element)
open BlsFp6Mul (fromFp fromFp2 toFp2)
open BlsG2Neg (Point)
open BlsG2Double (representative)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Montgomery (Limbs)

def packed (v : Nat × Nat) : Element := ⟨toLE 48 v.1, toLE 48 v.2⟩

def one : Element := ⟨toLE 48 (2 ^ 384 % modulus), toLE 48 0⟩
def twist : Element :=
  let four := toLE 48 (4 * 2 ^ 384 % modulus)
  ⟨four, four⟩

theorem one_eq : one = coordinate Fp2.one := by
  unfold one coordinate
  change BlsFp2Add.Element.mk _ _ = ⟨toLE 48 (fromFp Fp.one), toLE 48 (fromFp Fp.zero)⟩
  rw [show fromFp Fp.zero = 0 by decide +kernel]
  congr 2

theorem twist_eq : twist = coordinate EthLib.Cryptography.Bls.G2.bTwist := by
  change twist = ⟨toLE 48 (fromFp (Fp.ofNat 4)), toLE 48 (fromFp (Fp.ofNat 4))⟩
  rw [fromFp, BlsFpFromBytes.limb_value]
  rfl

theorem packed_eq (a : Fp2) : packed (fromFp2 a) = coordinate a := rfl

theorem square_eq (a : Fp2) :
    BlsFp2SquareStandard.ethlibReference (coordinate a) = fromFp2 (a*a) := by
  change fromFp2 (toFp2 (representative (coordinate a)) * toFp2 (representative (coordinate a))) = _
  rw [invert_coordinate]

theorem product_eq (a b : Fp2) :
    BlsFp2MulStandard.ethlibReference (coordinate a) (coordinate b) = fromFp2 (a*b) := by
  change fromFp2 (toFp2 (representative (coordinate a)) * toFp2 (representative (coordinate b))) = _
  rw [invert_coordinate, invert_coordinate]

theorem sum_eq (a b : Fp2) :
    BlsFp2AddStandard.ethlibReference (coordinate a) (coordinate b) = fromFp2 (a+b) := by
  simp only [BlsFp2AddStandard.ethlibReference, BlsFp2AddStandard.toFp2, coordinate, field_value,
    BlsFp2Sqrt.roundtrip]
  rfl

private theorem neg_decode (n : Nat) :
    BlsFp2NegStandard.toFp n = BlsFp6Mul.toFp n := rfl

theorem neg_eq (a : Fp2) :
    BlsFp2NegStandard.reference (coordinate a) = fromFp2 (-a) := by
  have valid := coordinate_valid a
  rw [BlsFp2NegStandard.reference_eq_ethlib _ valid.1 valid.2]
  simp only [BlsFp2NegStandard.ethlibReference, coordinate, field_value, neg_decode, BlsFp2Sqrt.roundtrip]
  rfl

private theorem decode_component (a : Fp) (valid : ofLE (toLE 48 (fromFp a)) < modulus) :
    BlsFpCanonical.decode _ valid = a := by
  apply BlsFpSqrt.fromFp_injective
  unfold BlsFpCanonical.decode fromFp
  rw [Limbs.val_ofNat]
  have h : ofLE (toLE 48 (Limbs.val a.limbs)) = Limbs.val a.limbs := field_value a
  rw [h]
  exact Nat.mod_eq_of_lt (a.lt.trans (by decide +kernel : modulus < 2 ^ (32 * 12)))

theorem sign_eq (a : Fp2) :
    BlsFp2SignBit.reference (coordinate a).c0 (coordinate a).c1 =
      BitVec.ofNat 64 (Fp2.signBit a).toNat := by
  have valid := coordinate_valid a
  have lo : ofLE (coordinate a).c0 < modulus := valid.1
  have hi : ofLE (coordinate a).c1 < modulus := valid.2
  unfold BlsFp2SignBit.reference
  have l : BlsFpCanonical.decode (coordinate a).c0 lo = a.c0 := decode_component _ lo
  have h : BlsFpCanonical.decode (coordinate a).c1 hi = a.c1 := decode_component _ hi
  rw [dif_pos lo, dif_pos hi, l, h]

def rhs (x : Element) : Element :=
  let squared := packed (BlsFp2SquareStandard.ethlibReference x)
  let cube := packed (BlsFp2MulStandard.ethlibReference squared x)
  packed (BlsFp2AddStandard.ethlibReference cube twist)

theorem rhs_eq (x : Fp2) : rhs (coordinate x) = coordinate (equation x) := by
  dsimp only [rhs]
  rw [square_eq, packed_eq, product_eq, packed_eq, twist_eq, sum_eq, packed_eq]
  rfl

theorem root_eq (x : Fp2) :
    BlsFp2Sqrt.reference (rhs (coordinate x)) =
      (EthLib.Cryptography.Fp2.sqrt (equation x)).map fromFp2 := by
  rw [rhs_eq]
  change (EthLib.Cryptography.Fp2.sqrt (toFp2 (representative (coordinate (equation x))))).map _ = _
  rw [invert_coordinate]

#print axioms one_eq
#print axioms twist_eq
#print axioms neg_eq
#print axioms sign_eq
#print axioms rhs_eq
#print axioms root_eq
end Crypto.BlsG2Uncompress
