import Reference.BlsFp6Neg

namespace Crypto.BlsFp12Conjugate

open EthLib.Base.ByteOrder (ofLE)

structure Element where
  c0 : Crypto.BlsFp6Neg.Element
  c1 : Crypto.BlsFp6Neg.Element

abbrev Value := Crypto.BlsFp6Neg.Value × Crypto.BlsFp6Neg.Value

def representative (a : Crypto.BlsFp6Neg.Element) : Crypto.BlsFp6Neg.Value :=
  ((ofLE a.c0.c0, ofLE a.c0.c1), (ofLE a.c1.c0, ofLE a.c1.c1), (ofLE a.c2.c0, ofLE a.c2.c1))

/-- The quadratic extension automorphism fixes the constant coefficient and
negates the coefficient of the quadratic generator. -/
def reference (a : Element) : Value :=
  (representative a.c0, Crypto.BlsFp6Neg.reference a.c1)

end Crypto.BlsFp12Conjugate
