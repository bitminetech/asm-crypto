import Reference.BlsFp6MulV
import Proofs.BlsFp2MulNr.Limbs
import Proofs.BlsFp6Neg.Limbs

namespace Crypto.BlsFp6MulV

open Crypto.BlsFp6Neg (Coefficients)

def rotate (a : Coefficients) : Coefficients :=
  ⟨Crypto.BlsFp2MulNr.multiplyNonresidue a.c2, a.c0, a.c1⟩

theorem coefficients_reference (a : Coefficients) (canonical : a.canonical) :
    (rotate a).values = reference a.bytes :=
  Prod.ext (Crypto.BlsFp2MulNr.coefficients_reference _ canonical.2.2) (by
    have same (p : Crypto.BlsFp2Add.Coefficients) : p.values = representative p.bytes := by
      simp only [Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFp2Add.Coefficients.bytes,
        representative, Crypto.BlsFpNeg.ofLE_words]
    exact Prod.ext (same a.c0) (same a.c1))

end Crypto.BlsFp6MulV
