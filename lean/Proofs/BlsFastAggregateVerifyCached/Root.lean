import Reference.BlsFpSqrt
import Proofs.BlsG1Uncompress.ReferenceAgreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp
open Crypto.BlsG1Uncompress (specTail rootSpec)
open private square_candidate from Reference.BlsFpSqrt

theorem signed_root (y r : Fp) (square : r * r = y * y) :
    (if (r.signBit = true) = (y.signBit = true) then r else -r) = y := by
  rw [← pow_two,← pow_two] at square
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq
  · simp only [eq,if_true]
  subst r
  by_cases zero : y = 0
  · simp [zero]
  have pos : 0 < y.val := Nat.pos_of_ne_zero fun h => zero (Fp.ext (h.trans Fp.val_zero.symm))
  have bound := Fp.val_lt y
  have odd : Fp.modulus % 2 = 1 := by decide +kernel
  have signs : ¬(((-y).signBit = true) = (y.signBit = true)) := by
    simp only [Fp.signBit,Fp.val_neg,Nat.mod_eq_of_lt (by omega : Fp.modulus - y.val < Fp.modulus),
      decide_eq_true_eq]
    intro h
    have iff := Iff.of_eq h
    omega
  rw [if_neg signs,neg_neg]

theorem square_root (x y : Fp) (eq : y ^ 2 = x ^ 3 + 4) :
    specTail x (y.signBit = true) = .ok ⟨x,y,Fp.one⟩ := by
  have sq : y * y = x * x * x + Fp.ofNat 4 := by
    rw [Fp.ofNat_eq_natCast,← pow_two,eq]
    norm_num
    ring
  have good := square_candidate _ y sq
  have yes : Fp.sqrtCandidate (x * x * x + Fp.ofNat 4) * Fp.sqrtCandidate (x * x * x + Fp.ofNat 4) =
      x * x * x + Fp.ofNat 4 := by
    unfold Fp.sqrtCandidate
    rw [Fp.powLimbs_sqrtExponent]
    exact good
  rw [specTail,Fp.sqrt,if_pos (Fp.beq_iff.mpr yes),rootSpec,signed_root y _ (yes.trans sq.symm)]

#print axioms signed_root
#print axioms square_root

end Crypto.BlsFastAggregateVerifyCached
