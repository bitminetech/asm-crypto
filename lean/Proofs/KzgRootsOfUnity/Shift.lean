import Proofs.KzgFrPow.Exponent
import Proofs.KzgRootsOfUnity.Reference

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Kzg.FrPow (limb)

/-- Two adjacent 64-bit limbs produce one limb of a cross-limb right shift. -/
def shiftWindow (low high : BitVec 64) (k : Nat) : BitVec 64 :=
  (low >>> k) ||| (high <<< (64 - k))

private theorem limb_test (value i j : Nat) (fit : j < 64) :
    (limb value i).getLsbD j = value.testBit (j + 64 * i) := by
  simp only [limb, BitVec.getLsbD_ofNat, fit, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_comm (64 * i) j]

theorem shift_limb (value i k : Nat) (low : 1 ≤ k) (high : k < 64) :
    shiftWindow (limb value i) (limb value (i + 1)) k = limb (value >>> k) i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j jFit
  simp only [shiftWindow, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    limb_test _ _ _ jFit, Nat.testBit_shiftRight]
  by_cases cross : k + j < 64
  · have left : j < 64 - k := by omega
    simp only [limb_test _ _ _ cross, left, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false, jFit]
    rw [show k + j + 64 * i = k + (j + 64 * i) by omega]
  · have left : ¬ j < 64 - k := by omega
    have fit : j - (64 - k) < 64 := by omega
    have gone : (limb value i).getLsbD (k + j) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp only [gone, left, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, limb_test _ _ _ fit, jFit]
    rw [show j - (64 - k) + 64 * (i + 1) = k + (j + 64 * i) by omega]
    rfl

def modulusMinusOne : Nat := EthLib.Cryptography.Bls.Fr.modulus - 1

theorem modulus_top_zero : limb modulusMinusOne 4 = 0#64 := by decide +kernel

theorem exponent_word (i k : Nat) (positive : 1 ≤ k) (small : k ≤ 32) :
    limb (exponent (2 ^ k)) i =
      shiftWindow (limb modulusMinusOne i) (limb modulusMinusOne (i + 1)) k := by
  rw [exponent_shift]
  exact (shift_limb modulusMinusOne i k positive (by omega)).symm

end Crypto.Kzg.RootsOfUnity
