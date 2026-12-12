import Reference.Ed25519PointDecode
import Proofs.Ed25519PointDouble.Geometry

namespace Crypto.Ed25519.PointDecode

open PointEncode (prime)
open PointDouble (F)

theorem field_candidate {u v r : F} (u_eq : u = v * r ^ 2) (v_ne : v ≠ 0) :
    u * v ^ 3 * (u * v ^ 7) ^ exponent = r ^ ((prime + 3) / 4) := by
  have a : 4 + (1 + 7) * exponent = prime - 1 := by decide +kernel
  have b : 2 + 2 * exponent = (prime + 3) / 4 := by decide +kernel
  rw [u_eq, show v * r ^ 2 * v ^ 7 = v ^ (1 + 7) * r ^ 2 by ring,
    mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ = v ^ (4 + (1 + 7) * exponent) * r ^ (2 + 2 * exponent) := by
      rw [pow_add, pow_add]
      ring
    _ = _ := by rw [a, b, ZMod.pow_card_sub_one_eq_one v_ne, one_mul]

theorem combined_power (u v : F) (v_ne : v ≠ 0) :
    u * v ^ 3 * (u * v ^ 7) ^ exponent = (u / v) ^ ((prime + 3) / 8) := by
  have q : (prime + 3) / 8 = 1 + exponent := by decide +kernel
  have cycle : 3 + 7 * exponent + (1 + exponent) = prime - 1 := by decide +kernel
  rw [div_pow, q]
  apply (eq_div_iff (pow_ne_zero _ v_ne)).2
  rw [mul_pow, ← pow_mul]
  calc
    _ = u ^ (1 + exponent) * v ^ (3 + 7 * exponent + (1 + exponent)) := by
      rw [pow_add, pow_add, pow_add, pow_one]
      ring
    _ = _ := by rw [cycle, ZMod.pow_card_sub_one_eq_one v_ne, mul_one]

theorem candidate_square_for_root {u v r : F} (root : v * r ^ 2 = u) (v_ne : v ≠ 0) :
    let x := u * v ^ 3 * (u * v ^ 7) ^ exponent
    v * x ^ 2 = u ∨ v * x ^ 2 = -u := by
  dsimp only
  rw [field_candidate root.symm v_ne, ← pow_mul]
  have split : (prime + 3) / 4 * 2 = 2 + (prime - 1) / 2 := by decide +kernel
  rw [split, pow_add, ← mul_assoc, root]
  by_cases hz : r = 0
  · have hu : u = 0 := by rw [← root, hz]; simp
    simp [hu]
  · have h : (r ^ ((prime - 1) / 2)) ^ 2 = 1 ^ 2 := by
      rw [← pow_mul, show (prime - 1) / 2 * 2 = prime - 1 by decide +kernel,
        ZMod.pow_card_sub_one_eq_one hz, one_pow]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with h1 | hm1
    · left
      simp [h1]
    · right
      simp [hm1]

theorem sqrtMinusOneValue :
    sqrtMinusOne =
      19681161376707505956807079304988542015446066515923890162744021073123829784752 := by
  decide +kernel

theorem sqrtMinusOneSquare : (sqrtMinusOne : F) ^ 2 = -1 := by
  have h : sqrtMinusOne ^ 2 % prime = prime - 1 := by decide +kernel
  have hh := congrArg (fun n : Nat => (n : F)) h
  change ((sqrtMinusOne ^ 2 % prime : Nat) : F) = ((prime - 1 : Nat) : F) at hh
  rw [Nat.cast_sub (by decide +kernel : 1 ≤ prime), ZMod.natCast_self, zero_sub] at hh
  simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using hh

theorem denominator_ne (y : F) : (coefficient : F) * y ^ 2 + 1 ≠ 0 := by
  intro hz
  have eq : y ^ 2 = ((prime - coefficient : Nat) : F)⁻¹ := by
    have hn : (coefficient : F) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel)
    rw [Nat.cast_sub (by decide +kernel : coefficient ≤ prime), ZMod.natCast_self, zero_sub]
    rw [← one_div]
    apply (eq_div_iff (neg_ne_zero.mpr hn)).2
    linear_combination -hz
  let n := prime - coefficient
  have hn : (n : F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (by decide +kernel)
  have hi : (y⁻¹ : F) ^ 2 = (n : F) := by rw [inv_pow, eq, inv_inv]
  have hy : (y⁻¹ : F) ≠ 0 := by
    intro hy
    simp [hy] at hi
    exact hn hi.symm
  have hpow := ZMod.pow_card_sub_one_eq_one hy
  rw [show prime - 1 = 2 * ((prime - 1) / 2) by decide +kernel, pow_mul, hi] at hpow
  exact (show Nat.powMod n ((prime - 1) / 2) prime ≠ 1 % prime by decide +kernel)
    ((EthLib.Cryptography.PowMod.natCast_pow_eq_one_iff prime n _).mp hpow)

end Crypto.Ed25519.PointDecode
