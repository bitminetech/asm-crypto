import Proofs.BlsFp12CyclotomicSquare.SixthRoot

set_option autoImplicit false
set_option maxHeartbeats 35000
set_option maxRecDepth 4096

namespace Crypto.BlsFp12CyclotomicSquare

open scoped Crypto.BlsFp12CyclotomicSquare
open EthLib.Cryptography.Bls (Fp Fp2 Fp6 Fp12)

def towerRoot : Fp12 := ⟨0, 1⟩

private theorem tower_root_six : towerRoot ^ 6 = liftFp2 Fp2.xi := by
  apply Fp12.ext <;> apply Fp6.ext <;>
    simp [pow_succ, towerRoot, liftFp2, Fp6.mulByV, Fp2.mulByOnePlusI_eq, Fp2.xi]

private theorem tower_root_pow_q : towerRoot ^ q = liftFp2 sixthRoot * towerRoot := by
  conv_lhs =>
    rw [show q = 6 * ((q - 1) / 6) + 1 from (by decide +kernel), pow_succ, pow_mul, tower_root_six,
      ← map_pow]
  rw [sixth_root_def]

private def transform {F : Type} (scale : Nat → EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F)
    (a : Fp12 F) : Fp12 F :=
  ⟨⟨a.c0.c0, scale 2 a.c0.c1, scale 4 a.c0.c2⟩,
   ⟨scale 1 a.c1.c0, scale 3 a.c1.c1, scale 5 a.c1.c2⟩⟩

private def scalePower {R : Type} [Monoid R] (omega : R) (n : Nat) (a : R) : R :=
  omega ^ n * a

/-- The diagonal action on the six coefficients in their original EthLib order. -/
def twist (omega : Fp2) (a : Fp12) : Fp12 :=
  transform (scalePower omega) a

theorem twist_eq (omega : Fp2) (a : Fp12) :
    twist omega a =
      ⟨⟨a.c0.c0, omega ^ 2 * a.c0.c1, omega ^ 4 * a.c0.c2⟩,
       ⟨omega * a.c1.c0, omega ^ 3 * a.c1.c1, omega ^ 5 * a.c1.c2⟩⟩ := by
  simp only [twist, transform, scalePower, pow_one]

private def evaluate {K R : Type} [Semiring K] [Semiring R]
    (f : K →+* R) (w : R) (a b c d e g : K) : R :=
  f a + f b * w ^ 1 + f c * w ^ 2 + f d * w ^ 3 + f e * w ^ 4 + f g * w ^ 5

private def readBasis {F R : Type}
    (evaluate : EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F →
      EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F →
      EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F → R)
    (a : Fp12 F) : R :=
  evaluate a.c0.c0 a.c1.c0 a.c0.c1 a.c1.c1 a.c0.c2 a.c1.c2

private theorem read_transform {F R : Type}
    (evaluate : EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F →
      EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F →
      EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F → R)
    (scale : Nat → EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F) (a : Fp12 F) :
    readBasis evaluate (transform scale a) =
      evaluate a.c0.c0 (scale 1 a.c1.c0) (scale 2 a.c0.c1) (scale 3 a.c1.c1)
        (scale 4 a.c0.c2) (scale 5 a.c1.c2) := rfl

private def evaluateBasis (a : Fp12) : Fp12 :=
  readBasis (evaluate liftFp2 towerRoot) a

private theorem evaluate_basis (a : Fp12) : evaluateBasis a = a := by
  apply Fp12.ext <;> apply Fp6.ext <;>
    simp [evaluateBasis, readBasis, evaluate, towerRoot, liftFp2, pow_succ, Fp6.mulByV, Fp2.mulByOnePlusI_eq]

private opaque raiseQWitness :
    {f : Fp12 →+* Fp12 // ∀ a, f a = a ^ q} :=
  ⟨iterateFrobenius Fp12 Fp.modulus 2, fun _ => rfl⟩

private abbrev raiseQ := raiseQWitness.val

private theorem raise_q (a : Fp12) : raiseQ a = a ^ q := raiseQWitness.property a

private theorem raise_coeff (b : Fp2) : raiseQ (liftFp2 b) = liftFp2 b := by
  rw [raise_q, ← map_pow, fp2_pow_q]

private theorem raise_term (b : Fp2) (n : Nat) :
    raiseQ (liftFp2 b * towerRoot ^ n) = liftFp2 (sixthRoot ^ n * b) * towerRoot ^ n := by
  have root : raiseQ towerRoot = liftFp2 sixthRoot * towerRoot := (raise_q towerRoot).trans tower_root_pow_q
  rw [map_mul, raise_coeff, map_pow, root, mul_pow, ← map_pow, map_mul]
  ring

private theorem evaluate_map {K R : Type} [Semiring K] [Semiring R]
    (f : K →+* R) (w : R) (raise : R →+* R) (scale : Nat → K → K)
    (coeff : ∀ b, raise (f b) = f b)
    (term : ∀ b (n : Nat), raise (f b * w ^ n) = f (scale n b) * w ^ n)
    (a b c d e g : K) :
    raise (evaluate f w a b c d e g) =
      evaluate f w a (scale 1 b) (scale 2 c) (scale 3 d) (scale 4 e) (scale 5 g) := by
  simp only [evaluate, map_add, coeff, term]

private theorem evaluate_twist (a : Fp12) (omega : Fp2) :
    evaluateBasis (twist omega a) =
      evaluate liftFp2 towerRoot a.c0.c0 (scalePower omega 1 a.c1.c0)
        (scalePower omega 2 a.c0.c1) (scalePower omega 3 a.c1.c1)
        (scalePower omega 4 a.c0.c2) (scalePower omega 5 a.c1.c2) :=
  read_transform (evaluate liftFp2 towerRoot) (scalePower omega) a

private theorem raise_basis (a : Fp12) :
    raiseQ (evaluateBasis a) = evaluateBasis (twist sixthRoot a) := by
  rw [evaluate_twist]
  exact evaluate_map liftFp2 towerRoot raiseQ (scalePower sixthRoot) raise_coeff raise_term
    a.c0.c0 a.c1.c0 a.c0.c1 a.c1.c1 a.c0.c2 a.c1.c2

theorem pow_q_eq_twist (a : Fp12) : a ^ q = twist sixthRoot a := by
  calc
    a ^ q = raiseQ a := (raise_q a).symm
    _ = raiseQ (evaluateBasis a) := congrArg raiseQ (evaluate_basis a).symm
    _ = evaluateBasis (twist sixthRoot a) := raise_basis a
    _ = twist sixthRoot a := evaluate_basis _

private theorem twist_coeff {R : Type} [CommSemiring R] (w a : R) (n : Nat) :
    w ^ n * (w ^ n * a) = (w ^ 2) ^ n * a := by
  rw [← mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm n 2, pow_mul]

private theorem transform_comp {F : Type}
    (f g : Nat → EthLib.Cryptography.Fp2 F → EthLib.Cryptography.Fp2 F) (a : Fp12 F)
    (compose : ∀ n x, f n (f n x) = g n x) :
    transform f (transform f a) = transform g a := by
  simp only [transform, compose]

private theorem twist_twist (omega : Fp2) (a : Fp12) :
    twist omega (twist omega a) = twist (omega ^ 2) a :=
  transform_comp (scalePower omega) (scalePower (omega ^ 2)) a
    (fun n b => twist_coeff omega b n)

theorem pow_q_squared_eq_twist (a : Fp12) : a ^ (q ^ 2) = twist (sixthRoot ^ 2) a := by
  calc
    a ^ (q ^ 2) = (a ^ q) ^ q := by rw [pow_two q, pow_mul]
    _ = twist sixthRoot (a ^ q) := pow_q_eq_twist _
    _ = twist sixthRoot (twist sixthRoot a) := congrArg (twist sixthRoot) (pow_q_eq_twist a)
    _ = twist (sixthRoot ^ 2) a := twist_twist _ _

end Crypto.BlsFp12CyclotomicSquare
