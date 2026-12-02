import Reference.AES128CTR

namespace Crypto.AES128CTR

/-- Both checks use unsigned words. Keeping them separate also covers a
required size that is larger than the greatest representable capacity. -/
theorem capacity_guard (capacity count : BitVec 64) :
    (capacity.toNat < 24 ∨ (capacity - 24#64).toNat < count.toNat) ↔
      capacity.toNat < 24 + count.toNat := by
  by_cases small : capacity.toNat < 24
  · have short : capacity.toNat < 24 + count.toNat := by omega
    simp only [small, true_or, short]
  · have enough : 24 ≤ capacity.toNat := by omega
    have remaining : (capacity - 24#64).toNat = capacity.toNat - 24 := by
      rw [BitVec.toNat_sub]
      change (2 ^ 64 - 24 + capacity.toNat) % 2 ^ 64 = capacity.toNat - 24
      have := capacity.isLt
      omega
    simp only [small, false_or, remaining]
    omega

end Crypto.AES128CTR
