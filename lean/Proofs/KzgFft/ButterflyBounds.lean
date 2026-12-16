import Proofs.KzgFft.Index

namespace Crypto.Kzg.Fft

theorem butterfly_bounds {k d m j : Nat} (hk : k < 59) (size : 2^k = m*(2*2^d))
    (hj : j < m*2^d) : d < 59 ∧ j < 2^64 := by
  have pos : 1 ≤ m := by
    by_contra! h
    simp [show m = 0 by omega] at hj
  have width := Nat.mul_le_mul_right (2^d) pos
  rw [Nat.one_mul] at width
  rw [← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc] at size
  have fit := pow_fit (k := k) (by omega)
  have : d < k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  omega
end Crypto.Kzg.Fft
