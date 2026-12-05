import Proofs.BlsFp12MulLine.Flow
import Reference.BlsFp2Sub
import Reference.BlsFp2MulNr

namespace Crypto.BlsFp12MulLine

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp6Mul (toFp2 fromFp2 fp2_add fp2_sub fp2_mul fp2_nonresidue)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFpNeg (ofLE_words)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem add2_value (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    fromFp2 (toFp2 (representative a.bytes) + toFp2 (representative b.bytes)) =
      BlsFp2Add.reference a.bytes b.bytes := by
  rw [fp2_add, decoded_fp2 a ha, decoded_fp2 b hb]
  simp only [BlsFp2Add.reference, BlsFpAdd.reference, BlsFp6Mul.add,
    Coefficients.bytes, Coefficients.values, ofLE_words]

theorem subtract2_value (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    fromFp2 (toFp2 (representative a.bytes) - toFp2 (representative b.bytes)) =
      BlsFp2Sub.reference a.bytes b.bytes := by
  rw [fp2_sub, decoded_fp2 a ha, decoded_fp2 b hb]
  simp only [BlsFp2Sub.reference, BlsFpSub.reference, BlsFp6Mul.subtract, BlsFp2Mul.subtract,
    Coefficients.bytes, Coefficients.values, ofLE_words]

theorem multiply2_value (a b : Coefficients) (ha : a.canonical) (hb : b.canonical) :
    fromFp2 (toFp2 (representative a.bytes) * toFp2 (representative b.bytes)) =
      BlsFp2Mul.reference a.bytes b.bytes := by
  rw [fp2_mul, decoded_fp2 a ha, decoded_fp2 b hb]
  simp only [BlsFp2Mul.reference, BlsFp6Mul.product,
    Coefficients.bytes, Coefficients.values, ofLE_words]

theorem twist2_value (a : Coefficients) (ha : a.canonical) :
    fromFp2 (toFp2 (representative a.bytes)).mulByOnePlusI = BlsFp2MulNr.reference a.bytes := by
  rw [fp2_nonresidue, decoded_fp2 a ha]
  simp only [BlsFp2MulNr.reference, BlsFp6Mul.nonresidue,
    Coefficients.bytes, Coefficients.values, ofLE_words]

end Crypto.BlsFp12MulLine
