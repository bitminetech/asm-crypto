import Reference.BlsFp2Sub
import Proofs.BlsFp2Add.Limbs
import Proofs.BlsFpSub.Limbs

namespace Crypto.BlsFp2Sub

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpSub (subtractResidues residues_reference)

def subtractCoefficients (a b : Coefficients) : Coefficients :=
  ⟨subtractResidues a.c0 b.c0, subtractResidues a.c1 b.c1⟩

theorem coefficients_reference (a b : Coefficients) (left : a.canonical) (right : b.canonical) :
    (subtractCoefficients a b).values = reference a.bytes b.bytes := by
  exact Prod.ext (residues_reference _ _ left.1 right.1) (residues_reference _ _ left.2 right.2)

end Crypto.BlsFp2Sub
