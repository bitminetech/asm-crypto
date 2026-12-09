import EthLib.Base.Proofs.Pow
import Proofs.P256PointDouble.Homogeneous

-- The no-root certificate and proof below are copied from EthLib Order.lean
-- at 784bccaf1632af158cbe8fd7c056137cfd6c47b8, with reduced imports.
namespace EthLib.Cryptography.Secp256r1
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def residueMul (s t : Fp × Fp × Fp) : Fp × Fp × Fp :=
  let c0 := s.1 * t.1
  let c1 := s.1 * t.2.1 + s.2.1 * t.1
  let c2 := s.1 * t.2.2 + s.2.1 * t.2.1 + s.2.2 * t.1
  let c3 := s.2.1 * t.2.2 + s.2.2 * t.2.1
  let c4 := s.2.2 * t.2.2
  (c0 - b * c3, c1 - a * c3 - b * c4, c2 - a * c4)

/-- `s^e` mod `f`, for `e < 2^fuel`, by square and multiply with the product of residues. -/
private def residuePow (fuel : Nat) (s : Fp × Fp × Fp) (e : Nat) : Fp × Fp × Fp :=
  @Base.powBits _ ⟨residueMul⟩ ⟨(1, 0, 0)⟩ fuel s e

/-- The value of a residue at `x`. -/
private def residueEval (x : ZMod Fp.modulus) (s : Fp × Fp × Fp) : ZMod Fp.modulus :=
  Fp.toZMod s.1 + Fp.toZMod s.2.1 * x + Fp.toZMod s.2.2 * x * x

private theorem residueEval_mul {x : ZMod Fp.modulus} (hx : x * x * x + Fp.toZMod a * x + Fp.toZMod b = 0)
    (s t : Fp × Fp × Fp) : residueEval x (residueMul s t) = residueEval x s * residueEval x t := by
  simp only [residueEval, residueMul, map_add, map_sub, map_mul]
  linear_combination (-(Fp.toZMod s.2.1 * Fp.toZMod t.2.2 + Fp.toZMod s.2.2 * Fp.toZMod t.2.1)
    - Fp.toZMod s.2.2 * Fp.toZMod t.2.2 * x) * hx

private theorem residueEval_pow {x : ZMod Fp.modulus} (hx : x * x * x + Fp.toZMod a * x + Fp.toZMod b = 0)
    (fuel : Nat) (s : Fp × Fp × Fp) (e : Nat) (he : e < 2 ^ fuel) :
    residueEval x (residuePow fuel s e) = residueEval x s ^ e :=
  @Base.map_powBits _ _ ⟨residueMul⟩ ⟨(1, 0, 0)⟩ _ (residueEval x) (residueEval_mul hx)
    (by show residueEval x (1, 0, 0) = 1; simp [residueEval]) fuel s e he

/-- An inverse of `X^p - X` mod `f`, computed outside Lean and checked by the kernel. -/
private def residueInv : Fp × Fp × Fp :=
  (0xa969487079f1744798bf0de6fded091b66e9d328eb0645fe5d979d1339b7f47f,
    0xa4a08891884100c13323460107a8d28eede4387fa3e6e9bfebec9f6d72d0b5cc,
    0x4cde11cf86cb876cd59cf0115813c55af0ecd3cda667d98bb9a347a56aa74a6d)

/-- `X^p - X` mod `f`. -/
private def frobeniusSubX : Fp × Fp × Fp :=
  let g := residuePow 256 (0, 1, 0) Fp.modulus
  (g.1, g.2.1 - 1, g.2.2)

/-- The kernel computes `X^p mod f` and checks that `X^p - X` is invertible mod `f`. -/
private theorem residueInv_mul : residueMul residueInv frobeniusSubX = (1, 0, 0) := by decide +kernel

/-- `x^3 + a x + b` has no root in `Fp`.

At a root `x`, the residue `X^p - X` takes the value `x^p - x = 0`, so it has no inverse mod `f`. -/
theorem cubic_ne_zero (x : ZMod Fp.modulus) : x * x * x + Fp.toZMod a * x + Fp.toZMod b ≠ 0 := by
  intro hx
  have h := congrArg (residueEval x) residueInv_mul
  have hfrob : residueEval x frobeniusSubX = 0 := by
    have hg := residueEval_pow hx 256 (0, 1, 0) Fp.modulus (by decide)
    simp only [residueEval, Fp.toZMod_zero, Fp.toZMod_one, zero_add, one_mul, zero_mul, add_zero] at hg
    simp only [frobeniusSubX, residueEval, Fp.toZMod_sub, Fp.toZMod_one]
    rw [ZMod.pow_card] at hg
    linear_combination hg
  rw [residueEval_mul hx, hfrob, mul_zero] at h
  exact absurd h (by simp [residueEval])


end EthLib.Cryptography.Secp256r1
