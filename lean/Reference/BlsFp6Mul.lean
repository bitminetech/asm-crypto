import Reference.BlsFp6MulV
import Reference.BlsFp2Mul

namespace Crypto.BlsFp6Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Neg (Element Value)

/-- Addition in the quadratic coefficient field, on Montgomery representatives. -/
def add (a b : Nat × Nat) : Nat × Nat :=
  ((a.1 + b.1) % modulus, (a.2 + b.2) % modulus)

/-- Multiply a quadratic coefficient by the cubic nonresidue (1 + u). -/
def nonresidue (a : Nat × Nat) : Nat × Nat :=
  ((a.1 + modulus - a.2) % modulus, (a.1 + a.2) % modulus)

/-- Direct polynomial multiplication followed by reduction at v³ = 1 + u. -/
def reference (a b : Element) : Value :=
  let product := Crypto.BlsFp2Mul.reference
  (add (product a.c0 b.c0) (nonresidue (add (product a.c1 b.c2) (product a.c2 b.c1))),
   add (add (product a.c0 b.c1) (product a.c1 b.c0)) (nonresidue (product a.c2 b.c2)),
   add (add (product a.c0 b.c2) (product a.c1 b.c1)) (product a.c2 b.c0))

end Crypto.BlsFp6Mul
