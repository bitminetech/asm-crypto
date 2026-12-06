import Reference.BlsFp6MulEthLib
import EthLib.Cryptography.Proofs.Bls.FpZMod

namespace Crypto.BlsFpSqrt

open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFpNeg (modulus)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs)

/-- The ordinary entry supplies the fixed exponent as six little-endian limbs. -/
def exponent : Nat := (modulus + 1) / 4

/-- The root as a canonical Montgomery representative. Failure produces no result. -/
def reference (a : Nat) : Option Nat :=
  ((Fp.sqrt (toFp a)).toOption.map fromFp)

theorem fromFp_canonical (a : Fp) : fromFp a < modulus :=
  a.lt

set_option exponentiation.threshold 384 in
theorem from_toFp (a : Nat) (canonical : a < modulus) : fromFp (toFp a) = a := by
  unfold fromFp toFp
  rw [Limbs.val_ofNat, Nat.mod_eq_of_lt canonical, Nat.mod_eq_of_lt]
  exact canonical.trans (by decide : modulus < 2 ^ (32 * 12))

theorem fromFp_injective : Function.Injective fromFp := by
  intro a b equal
  cases a
  cases b
  unfold fromFp at equal
  cases Limbs.val_injective equal
  rfl

/-- The fixed Montgomery power, square and representation comparison used by
    each linked wrapper implement the pinned EthLib decision. -/
theorem reference_of_candidate (a : Nat) (canonical : a < modulus) :
    let root := Fp.powNat (toFp a) exponent
    reference a = if fromFp (root * root) = a then some (fromFp root) else none := by
  dsimp only
  unfold reference Fp.sqrt Fp.sqrtCandidate
  rw [Fp.powLimbs_sqrtExponent]
  change ((if (Fp.powNat (toFp a) exponent * Fp.powNat (toFp a) exponent).beq (toFp a)
    then Except.ok (Fp.powNat (toFp a) exponent) else Except.error _).toOption.map fromFp) = _
  by_cases equal : fromFp (Fp.powNat (toFp a) exponent * Fp.powNat (toFp a) exponent) = a
  · have rootEquals := fromFp_injective (equal.trans (from_toFp a canonical).symm)
    rw [if_pos equal, if_pos (Fp.beq_iff.mpr rootEquals)]
    rfl
  · have compare : (Fp.powNat (toFp a) exponent * Fp.powNat (toFp a) exponent).beq (toFp a) ≠ true := by
      intro computed
      apply equal
      exact (congrArg fromFp (Fp.beq_iff.mp computed)).trans (from_toFp a canonical)
    rw [if_neg equal, if_neg compare]
    rfl

private theorem square_candidate (a y : Fp) (square : y * y = a) :
    let root := Fp.powNat a exponent
    root * root = a := by
  dsimp only
  apply Fp.toZMod.injective
  have image : Fp.toZMod y * Fp.toZMod y = Fp.toZMod a := by
    rw [← Fp.toZMod_mul, square]
  have exponent_step : 2 * (exponent + exponent) = Fp.modulus - 1 + 2 := by
    decide +kernel
  rw [Fp.toZMod_mul, Fp.toZMod_powNat, ← pow_add, ← image, ← pow_two, ← pow_mul,
    exponent_step, pow_add]
  by_cases nonzero : Fp.toZMod y = 0
  · simp [nonzero]
  · rw [ZMod.pow_card_sub_one_eq_one nonzero, one_mul]

theorem failure_iff_not_square (a : Nat) (canonical : a < modulus) :
    reference a = none ↔ ¬ ∃ y : Fp, y * y = toFp a := by
  rw [reference_of_candidate a canonical]
  let root := Fp.powNat (toFp a) exponent
  change (if fromFp (root * root) = a then some (fromFp root) else none) = none ↔ _
  constructor
  · intro failed ⟨y, ySquare⟩
    have rootSquare : root * root = toFp a := square_candidate _ y ySquare
    rw [rootSquare, from_toFp a canonical, if_pos rfl] at failed
    cases failed
  · intro noSquare
    rw [if_neg]
    intro equal
    exact noSquare ⟨root, fromFp_injective (equal.trans (from_toFp a canonical).symm)⟩

def status (result : Option Nat) : Nat := if result.isSome then 0 else 10

end Crypto.BlsFpSqrt
