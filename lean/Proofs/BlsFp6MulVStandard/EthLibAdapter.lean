import Reference.BlsFp6MulVStandard
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp2MulNrStandard.EthLibAdapter

namespace Crypto.BlsFp6MulVStandard

open Crypto.BlsFp6Neg (Coefficients Value)
open Crypto.BlsFp2MulNrStandard (decode)
open Crypto.BlsFpNeg (ofLE_words)

theorem ethlib_agreement (a : Coefficients) (ha : a.canonical) :
    ethlibReference a.bytes = Crypto.BlsFp6MulV.reference a.bytes :=
  Crypto.BlsFp12Mul.value_rotate a ha

theorem output_canonical {a out : Coefficients}
    (h : out.values = ethlibReference a.bytes) : out.canonical :=
  Crypto.BlsFp12Mul.validated_output out _ h

def decodeFp6 (v : Value) := (decode v.1, decode v.2.1, decode v.2.2)

def multiplyByV (v : Value) :=
  let (realPart, imaginaryPart) := decode v.2.2
  ((realPart - imaginaryPart, realPart + imaginaryPart), decode v.1, decode v.2.1)

theorem decoded_ethlib_agreement (a : Coefficients) (ha : a.canonical) :
    decodeFp6 (ethlibReference a.bytes) = multiplyByV a.values := by
  rw [ethlib_agreement a ha]
  have lo : EthLib.Base.ByteOrder.ofLE a.c2.bytes.c0 < Crypto.BlsFpNeg.modulus := by
    simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using ha.2.2.1
  have hi : EthLib.Base.ByteOrder.ofLE a.c2.bytes.c1 < Crypto.BlsFpNeg.modulus := by
    simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using ha.2.2.2
  have rotate := Crypto.BlsFp2MulNrStandard.decoded_ethlib_agreement a.c2.bytes lo hi
  rw [Crypto.BlsFp2MulNrStandard.ethlib_agreement _ lo hi] at rotate
  simp only [decodeFp6, multiplyByV, Crypto.BlsFp6MulV.reference,
    Crypto.BlsFp6MulV.representative, Coefficients.bytes, Coefficients.values,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFp2Add.Coefficients.bytes,
    ofLE_words] at rotate ⊢
  exact Prod.ext rotate rfl

#print axioms ethlib_agreement
#print axioms output_canonical
#print axioms decoded_ethlib_agreement

end Crypto.BlsFp6MulVStandard
