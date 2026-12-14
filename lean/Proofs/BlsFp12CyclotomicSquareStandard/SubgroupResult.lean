import Proofs.BlsFp12CyclotomicSquareStandard.Plan
import Proofs.BlsFp12CyclotomicSquare.Correctness

namespace Crypto.BlsFp12CyclotomicSquareStandard

/-- The coefficient formula is total. On subgroup inputs the decoded
    value also gives the ordinary field square. -/
theorem square_of_value {a : Inputs} {v} (h : v = reference a)
    (member : BlsFp12CyclotomicSquare.InSubgroup (decode a)) :
    v = BlsFp12Mul.fromFp12 (BlsFp12CyclotomicSquare.reference (decode a)) := by
  rw [h, reference, BlsFp12CyclotomicSquare.ethlib_cyclotomic_square_correct _ member]
  rfl

end Crypto.BlsFp12CyclotomicSquareStandard
