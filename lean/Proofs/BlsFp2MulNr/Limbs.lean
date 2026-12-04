import Reference.BlsFp2MulNr
import Proofs.BlsFpSub.Limbs
import Proofs.BlsFp2Add.Limbs

namespace Crypto.BlsFp2MulNr

open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpSub (subtractResidues)
open Crypto.BlsFpAdd (addResidues)

def multiplyNonresidue (a : Coefficients) : Coefficients :=
  ⟨subtractResidues a.c0 a.c1, addResidues a.c0 a.c1⟩

theorem coefficients_reference (a : Coefficients) (canonical : a.canonical) :
    (multiplyNonresidue a).values = reference a.bytes :=
  Prod.ext (Crypto.BlsFpSub.residues_reference _ _ canonical.1 canonical.2)
    (Crypto.BlsFpAdd.residues_reference _ _ canonical.1 canonical.2)

end Crypto.BlsFp2MulNr
