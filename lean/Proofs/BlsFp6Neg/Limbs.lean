import Reference.BlsFp6Neg
import Proofs.BlsFp2Neg.Limbs

namespace Crypto.BlsFp6Neg

structure Coefficients where
  c0 : Crypto.BlsFp2Add.Coefficients
  c1 : Crypto.BlsFp2Add.Coefficients
  c2 : Crypto.BlsFp2Add.Coefficients

def Coefficients.bytes (s : Coefficients) : Element := ⟨s.c0.bytes, s.c1.bytes, s.c2.bytes⟩
def Coefficients.values (s : Coefficients) : Value := (s.c0.values, s.c1.values, s.c2.values)
def Coefficients.canonical (s : Coefficients) : Prop := s.c0.canonical ∧ s.c1.canonical ∧ s.c2.canonical

def negateCoefficients (a : Coefficients) : Coefficients :=
  ⟨Crypto.BlsFp2Neg.negateCoefficients a.c0, Crypto.BlsFp2Neg.negateCoefficients a.c1,
    Crypto.BlsFp2Neg.negateCoefficients a.c2⟩

theorem coefficients_reference (a : Coefficients) (left : a.canonical) :
    (negateCoefficients a).values = reference a.bytes := by
  exact Prod.ext (Crypto.BlsFp2Neg.coefficients_reference _ left.1)
    (Prod.ext (Crypto.BlsFp2Neg.coefficients_reference _ left.2.1)
      (Crypto.BlsFp2Neg.coefficients_reference _ left.2.2))

end Crypto.BlsFp6Neg
