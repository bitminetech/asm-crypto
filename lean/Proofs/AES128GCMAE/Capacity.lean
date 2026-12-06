import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

namespace Crypto.AES128GCMAE

/-- Both checks use unsigned words. Keeping them separate also covers a
required size that is larger than the greatest representable capacity. -/
theorem capacity_guard (capacity count : BitVec 64) :
    (capacity.toNat < 40 ∨ (capacity - 40#64).toNat < count.toNat) ↔
      capacity.toNat < 40 + count.toNat := by
  by_cases small : capacity.toNat < 40
  · have short : capacity.toNat < 40 + count.toNat := by omega
    simp only [small, true_or, short]
  · have enough : 40 ≤ capacity.toNat := by omega
    have remaining : (capacity - 40#64).toNat = capacity.toNat - 40 := by
      rw [BitVec.toNat_sub]
      change (2 ^ 64 - 40 + capacity.toNat) % 2 ^ 64 = capacity.toNat - 40
      have := capacity.isLt
      omega
    simp only [small, false_or, remaining]
    omega

end Crypto.AES128GCMAE
