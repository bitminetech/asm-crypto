import Reference.BlsFp6Sub
import Proofs.BlsFp2Sub.Limbs

namespace Crypto.BlsFp6Sub

structure Coefficients where
  c0 : Crypto.BlsFp2Add.Coefficients
  c1 : Crypto.BlsFp2Add.Coefficients
  c2 : Crypto.BlsFp2Add.Coefficients

def Coefficients.bytes (s : Coefficients) : Element := ⟨s.c0.bytes, s.c1.bytes, s.c2.bytes⟩
def Coefficients.values (s : Coefficients) : Value := (s.c0.values, s.c1.values, s.c2.values)
def Coefficients.canonical (s : Coefficients) : Prop := s.c0.canonical ∧ s.c1.canonical ∧ s.c2.canonical

def subtractCoefficients (a b : Coefficients) : Coefficients :=
  ⟨Crypto.BlsFp2Sub.subtractCoefficients a.c0 b.c0, Crypto.BlsFp2Sub.subtractCoefficients a.c1 b.c1,
    Crypto.BlsFp2Sub.subtractCoefficients a.c2 b.c2⟩

theorem coefficients_reference (a b : Coefficients) (left : a.canonical) (right : b.canonical) :
    (subtractCoefficients a b).values = reference a.bytes b.bytes := by
  exact Prod.ext (Crypto.BlsFp2Sub.coefficients_reference _ _ left.1 right.1)
    (Prod.ext (Crypto.BlsFp2Sub.coefficients_reference _ _ left.2.1 right.2.1)
      (Crypto.BlsFp2Sub.coefficients_reference _ _ left.2.2 right.2.2))

end Crypto.BlsFp6Sub
