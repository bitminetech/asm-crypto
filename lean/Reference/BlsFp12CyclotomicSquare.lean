import EthLib.Cryptography.Proofs.Bls.Fp12
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open EthLib.Cryptography.Bls (Fp Fp2 Fp6 Fp12)

/-- The assembly squares in the y² = ξ basis using two Fp2 products. -/
private def squareQuartic (c d : Fp2) : Fp2 × Fp2 :=
  let t := c * d
  ((c + d) * (d.mulByOnePlusI + c) - t - t.mulByOnePlusI, t + t)

/-- The six resulting coefficients in the assembly's Fp6 × Fp6 order. -/
def coefficientSquare (a : Fp12) : Fp12 :=
  let s0 := squareQuartic a.c0.c0 a.c1.c1
  let s1 := squareQuartic a.c1.c0 a.c0.c2
  let s2 := squareQuartic a.c0.c1 a.c1.c2
  let minus := fun t x : Fp2 => (t - x) + (t - x) + t
  let plus := fun t x : Fp2 => (t + x) + (t + x) + t
  ⟨⟨minus s0.1 a.c0.c0, minus s1.1 a.c0.c1, minus s2.1 a.c0.c2⟩,
   ⟨plus s2.2.mulByOnePlusI a.c1.c0, plus s0.2 a.c1.c1, plus s1.2 a.c1.c2⟩⟩

private theorem squareQuartic_match (c d : Fp2) :
    squareQuartic c d =
      ((c + d.mulByOnePlusI) * (c + d) - c * d - (c * d).mulByOnePlusI, c * d + c * d) := by
  unfold squareQuartic
  rw [add_comm d.mulByOnePlusI c, mul_comm (c + d) (c + d.mulByOnePlusI)]

theorem coefficient_formula (a : Fp12) : coefficientSquare a = a.cyclotomicSquare := by
  simp only [coefficientSquare, Fp12.cyclotomicSquare, squareQuartic_match]

/-- The required input condition is membership in the multiplicative cyclotomic subgroup. -/
def InSubgroup (a : Fp12) : Prop :=
  a ^ (Fp.modulus ^ 4 - Fp.modulus ^ 2 + 1) = 1

/-- Arithmetic reference, expressed as the ordinary square in the pinned field. -/
def reference (a : Fp12) : Fp12 := a * a

end Crypto.BlsFp12CyclotomicSquare
