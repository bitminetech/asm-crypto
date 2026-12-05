import Proofs.BlsFp12CyclotomicPow.Exponent

namespace Crypto.BlsFp12CyclotomicPow

theorem shifted_nat (exponent : BitVec 64) (low : Nat) :
    (exponent >>> low).toNat = highBits exponent low := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, highBits]

theorem prefix_above_top (exponent : BitVec 64) (nonzero : exponent ≠ 0#64)
    {low : Nat} (above : topBit exponent < low) : highBits exponent low = 0 := by
  have bound := (top_bounds exponent nonzero).2
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide : 0 < 2) above))

theorem top_set (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    exponent.getLsbD (topBit exponent) = true := by
  have next := prefix_next exponent (topBit exponent)
  rw [prefix_top exponent nonzero, prefix_above_top exponent nonzero (Nat.lt_succ_self _)] at next
  cases h : exponent.getLsbD (topBit exponent) <;> simp_all

theorem clz_in_word (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    exponent.clz.toNat < 64 := by
  have upper := BitVec.toNat_lt_two_pow_sub_clz (x := exponent)
  by_contra! h
  have hs : 64 - exponent.clz.toNat = 0 := by omega
  rw [hs] at upper
  simp at upper
  exact nonzero (BitVec.eq_of_toNat_eq upper)

theorem clz_top (exponent : BitVec 64) (nonzero : exponent ≠ 0#64) :
    63 - exponent.clz.toNat = topBit exponent := by
  have pos : exponent.toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
  apply Eq.symm
  apply (Nat.log2_eq_iff pos).mpr
  have lower := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) nonzero
  have upper := BitVec.toNat_lt_two_pow_sub_clz (x := exponent)
  have ltClz := clz_in_word exponent nonzero
  have lo : 64 - exponent.clz.toNat - 1 = 63 - exponent.clz.toNat := by omega
  have hi : 64 - exponent.clz.toNat = 63 - exponent.clz.toNat + 1 := by omega
  exact ⟨lo ▸ lower, hi ▸ upper⟩

end Crypto.BlsFp12CyclotomicPow
