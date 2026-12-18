import Reference.BlsSimpleSwu
import Reference.BlsFp2Sqrt
import Reference.BlsFp2Sgn0
import Reference.BlsFp2Neg
import Proofs.BlsFp6Mul.EthLibAdapter

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace Crypto.BlsSimpleSwu

open Crypto.BlsFp6Mul (Pair toFp2 fromFp2 toFp fromFp reduced add product fp2_add fp2_mul)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Bls.HashToCurve (Z Aprime Bprime simpleSwu)

open Crypto.BlsFp2Add (Element)
open EthLib.Cryptography.Montgomery (Limbs subLimbs_spec zero)

theorem encoded_reduced (a : Fp2) : reduced (fromFp2 a) := ⟨a.c0.lt,a.c1.lt⟩

theorem encode_decode (a : Pair) (h : reduced a) : fromFp2 (toFp2 a) = a :=
  Prod.ext ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt h.1))
    ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt h.2))

theorem fp_injective : Function.Injective fromFp := by
  intro a b h
  have limbs : a.limbs = b.limbs := Limbs.val_injective h
  cases a
  cases b
  cases limbs
  rfl

theorem decode_encode (a : Fp2) : toFp2 (fromFp2 a) = a := by
  have eq (x : Fp) : toFp (fromFp x) = x :=
    fp_injective ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt x.lt))
  cases a
  simp only [toFp2, fromFp2, eq]

def element (a : Pair) : Element := ⟨toLE 48 a.1, toLE 48 a.2⟩

set_option exponentiation.threshold 384 in
theorem field_bytes (n : Nat) (h : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide +kernel))]

theorem element_bytes (a : Pair) (h : reduced a) :
    (ofLE (element a).c0,ofLE (element a).c1) = a := by
  simp only [element,field_bytes a.1 h.1,field_bytes a.2 h.2]

def invert (a : Pair) := Crypto.BlsFp2Inverse.reference (element a)
def squareRoot (a : Pair) := Crypto.BlsFp2Sqrt.reference (element a)
def negate (a : Pair) := Crypto.BlsFp2Neg.reference (element a)
def sign (a : Pair) := Crypto.BlsFp2Sgn0.reference (element a).c0 (element a).c1

theorem invert_value (a : Fp2) : invert (fromFp2 a) = fromFp2 a.inverse := by
  rw [invert, Crypto.BlsFp2Inverse.reference, element_bytes _ (encoded_reduced a), decode_encode]

theorem root_value (a : Fp2) : squareRoot (fromFp2 a) = a.sqrt.map fromFp2 := by
  rw [squareRoot, Crypto.BlsFp2Sqrt.reference, element_bytes _ (encoded_reduced a), decode_encode]

theorem curve_value (a : Fp2) :
    Crypto.BlsSwuG.referenceValue (fromFp2 a) = fromFp2 (Crypto.BlsSwuG.curveValue a) := by
  rw [Crypto.BlsSwuG.referenceValue, decode_encode]

theorem neg_value (a : Fp2) : negate (fromFp2 a) = fromFp2 (-a) := by
  have neg (x : Fp) : fromFp (-x) = (modulus - fromFp x) % modulus := by
    change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params
      (zero (M := Fp.params)).limbs x.limbs) = _
    rw [subLimbs_spec]
    · rfl
    · exact (zero (M := Fp.params)).lt
    · exact x.lt
  simp only [negate, Crypto.BlsFp2Neg.reference, Crypto.BlsFpNeg.reference, element,
    fromFp2, field_bytes _ (show fromFp a.c0 < modulus from a.c0.lt),
    field_bytes _ (show fromFp a.c1 < modulus from a.c1.lt)]
  exact Prod.ext (neg a.c0).symm (neg a.c1).symm

theorem sign_value (a : Fp2) : sign (fromFp2 a) = BitVec.ofNat 64 a.sgn0.toNat := by
  have decode (x : Fp) (h : ofLE (toLE 48 (fromFp x)) < modulus) :
      Crypto.BlsFpCanonical.decode (toLE 48 (fromFp x)) h = x := by
    apply fp_injective
    unfold Crypto.BlsFpCanonical.decode fromFp
    rw [Limbs.val_ofNat]
    change ofLE (toLE 48 (fromFp x)) % _ = fromFp x
    rw [field_bytes (fromFp x) x.lt]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (show fromFp x < modulus from x.lt)
      (by decide +kernel))
  have valid (x : Fp) : ofLE (toLE 48 (fromFp x)) < modulus :=
    (field_bytes (fromFp x) x.lt).symm ▸ (show fromFp x < modulus from x.lt)
  unfold sign Crypto.BlsFp2Sgn0.reference
  simp only [element, fromFp2, dif_pos (valid _), decode]

#print axioms encoded_reduced
#print axioms encode_decode
#print axioms fp_injective
#print axioms decode_encode
#print axioms field_bytes
#print axioms element_bytes
#print axioms invert_value
#print axioms root_value
#print axioms curve_value
#print axioms neg_value
#print axioms sign_value

end Crypto.BlsSimpleSwu
