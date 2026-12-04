import Reference.BlsFp2Add
import Proofs.BlsFpAdd.Limbs

namespace Crypto.BlsFp2Add

open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpAdd (addResidues residues_reference)

structure Coefficients where
  c0 : Words
  c1 : Words

def Coefficients.bytes (a : Coefficients) : Element := ⟨a.c0.bytes, a.c1.bytes⟩

def Coefficients.values (a : Coefficients) : Nat × Nat := (a.c0.value, a.c1.value)

def Coefficients.canonical (a : Coefficients) : Prop := a.c0.value < modulus ∧ a.c1.value < modulus

def addCoefficients (a b : Coefficients) : Coefficients :=
  ⟨addResidues a.c0 b.c0, addResidues a.c1 b.c1⟩

theorem coefficients_reference (a b : Coefficients) (left : a.canonical) (right : b.canonical) :
    (addCoefficients a b).values = reference a.bytes b.bytes := by
  exact Prod.ext (residues_reference _ _ left.1 right.1) (residues_reference _ _ left.2 right.2)

end Crypto.BlsFp2Add
